"""Verify the 13-section Green 27 formalization. See README.md for usage."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from collections import Counter
import argparse, csv, hashlib, json, os, re, shutil, subprocess, tempfile, zipfile

if not __debug__:
    raise SystemExit("Run Python without -O.")
root = Path(__file__).resolve().parents[1]
record = root / "formal/merged_check"
manifest = json.loads((record / "modules.json").read_text(encoding="utf8"))
modules = {n: root / f for n, f in manifest["sources"].items()}
sha = lambda b: hashlib.sha256(b).hexdigest()
items = list(csv.DictReader((root / "output/Green27_Merged_Index.tsv").open(encoding="utf-8-sig"), delimiter="\t"))
assert len(modules) == 22 and len(items) == 133
paper_numbers = {e["item"] for e in items} - {"9", "13.mod", "7.2"}
assert len(paper_numbers) == 37
checks = {"CriticalReview":"CRITICAL TARGETS VERIFIED","ChaptersReview":"REPEATED SUMS AND JOINT TARGET VERIFIED",
          "WholeReview":"WHOLE REVIEW PASSED","RemainingReview":"REMAINING TARGETS VERIFIED",
          "LatestEndpoints":"TWO ENDPOINTS VERIFIED","FullAudit":"MERGED REVIEW PASSED"}

def check_log(name, log, replay):
    assert replay.strip() == "replaying " + name, name
    assert "sorryAx" not in log and "declaration uses 'sorry'" not in log and ": error" not in log, name
    if name in checks:
        assert checks[name] in log, name
    if name != "FullAudit":
        return
    lines = log.splitlines()
    assert Counter(l for l in lines if l.startswith("ITEM ")) == Counter(
        "ITEM " + e["item"] + " " + e["declaration"] + " OK" for e in items)
    assert "COUNT all 4446 proofs 3154" in lines
    assert {s.split()[1] for s in lines if s.startswith("COUNT ") and not s.startswith("COUNT all ")} == set(manifest["mathematics"])
    assert sum(s.startswith("TARGET ") for s in lines) == 20
    assert sum(s.startswith("TRACE ") for s in lines) == 12
    for target in ["Merged.theorem12", "Details.real_cutoff"]:
        assert "CRITICAL ONLY Green27.Repair." + target in lines
    assert "'Green27.Repair.Merged.headlines' depends on axioms: [propext, Classical.choice, Quot.sound]" in log

def records():
    archive = record / "evidence.zip"
    assert sha(archive.read_bytes()) == manifest["evidence_sha256"]
    with zipfile.ZipFile(archive) as z:
        for name, path in modules.items():
            b, r = z.read(name + ".build"), z.read(name + ".replay")
            info = json.loads(z.read(name + ".json"))
            assert info[".lean"] == sha(path.read_bytes()), path
            assert info[".build"] == sha(b) and info[".replay"] == sha(r), name
            if name == "FullAudit":
                assert (record / "FullAudit.build").read_bytes() == b
            check_log(name, b.decode(), r.decode())
    print("Source digests and recorded replay logs match for all 22 modules.", flush=True)

def paper(path):
    src = path.read_text(encoding="utf-8-sig")
    pat = r"\\section\{[^\n]*|\\begin\{(theorem|lemma|definition|proposition|corollary|claim|remark)\}.*?\\end\{\1\}"
    observed = {}
    sec = 0
    for m in re.finditer(pat, src, re.S):
        if m.group(1) is None:
            sec += 1
            n = 0
            continue
        n += 1
        observed[f"{sec}.{n}"] = sha(" ".join(m.group().split()).encode())
    expected = manifest["statements"]
    changed = sorted(k for k in observed.keys() | expected.keys() if observed.get(k) not in expected.get(k, []))
    if sec != 13 or changed:
        raise ValueError(f"Check manuscript version. Sections: {sec}. Different environments: {changed}")
    assert set(observed) - {"2.1", "2.2", "6.1", "7.2"} == paper_numbers
    print("The 41 numbered TeX environments match the indexed versions. This is a text comparison.")

def fresh(args):
    if args.lean:
        lean = args.lean.resolve()
    else:
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=root).strip()
        lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    checker = lean.with_name("leanchecker" + lean.suffix)
    packages = args.packages.resolve()
    assert checker.is_file(), checker
    v = subprocess.check_output([lean, "--version"], text=True)
    assert "4.32.0-rc1" in v and "b4812ae53eea93439ad5dce5a5c26591c31cb697" in v, v
    rev = subprocess.check_output(["git", "-C", str(packages / "mathlib"), "rev-parse", "HEAD"], text=True).strip()
    assert rev == "1082fe00c1d9aef84df818af79102460ba04ff85", rev
    libs = [q / ".lake/build/lib/lean" for q in sorted(packages.iterdir()) if (q / ".lake/build/lib/lean").is_dir()]
    assert libs and all(not (lib / (n + ".olean")).exists() for n in modules for lib in libs)
    print(v.strip(), "mathlib", rev, flush=True)
    with tempfile.TemporaryDirectory(prefix="g27_") as tmp:
        wd = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [wd] + libs)), LEAN_NUM_THREADS="2")
        deps = {}
        for name, path in modules.items():
            dst = wd / path.name
            shutil.copyfile(path, dst)
            s = dst.read_text(encoding="utf8")
            assert sha(path.read_bytes()) == sha(dst.read_bytes())
            code = re.sub(r'"(?:[^"\\]|\\.)*"','""',s)
            assert not re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b",code), name
            deps[name] = set(re.findall(r"^import\s+(\S+)",s,re.M)) & set(modules)

        def run(cmd):
            r = subprocess.run(cmd, env=env, cwd=wd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            t = r.stdout.decode("utf8", "replace")
            if r.returncode:
                raise RuntimeError(f"{cmd} failed\n{t[-6000:]}")
            return t

        def build(name):
            print("Building", name, flush=True)
            b = run([lean, "-j2", "-o", name + ".olean", name + ".lean"])
            r = run([checker, "--verbose", name])
            check_log(name, b, r)
            print("Built and replayed", name, flush=True)

        pending, done, running = dict(deps), set(), {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or running:
                for name, needs in list(pending.items()):
                    if len(running) >= args.jobs:
                        break
                    if needs <= done:
                        running[pool.submit(build, name)] = name
                        del pending[name]
                assert running, ("Cyclic dependencies",pending)
                for f in wait(running, return_when=FIRST_COMPLETED)[0]:
                    f.result()
                    done.add(running.pop(f))
        assert done == set(modules)
    print("Fresh build and kernel replay passed for all 22 modules.")

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", type=Path)
    ap.add_argument("--packages", type=Path, default=root / ".lake/packages")
    ap.add_argument("--jobs", type=int, default=1, help="Simultaneous independent modules")
    ap.add_argument("--records-only", action="store_true", help="Check archive only, without invoking Lean")
    ap.add_argument("--paper", type=Path, help="Optional 13-section TeX source for a text-level check")
    a=ap.parse_args()
    records()
    if a.paper:
        paper(a.paper)
    if a.records_only:
        print("Archive checks only. No new Lean invocation.")
    else:
        fresh(a)
