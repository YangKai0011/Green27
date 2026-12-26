"""Offline standalone verification, independent of all local Green27 caches.

Usage: python -B formal/verify_complete.py --lean PATH/TO/lean --packages PATH/TO/.lake/packages
By default the Lean executable is taken from the current Lake environment and packages from .lake/packages.
"""
from pathlib import Path
import os,sys,argparse,subprocess,re,tempfile,hashlib,json,shutil
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
root=Path(__file__).resolve().parent.parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean',type=Path,default=Path(shutil.which('lean') or 'lean'))
parser.add_argument('--packages',type=Path,default=root/'.lake/packages')
args=parser.parse_args()
lean=args.lean.resolve()
checker=lean.with_name("leanchecker"+lean.suffix)
packages=args.packages.resolve()
src=root/'output/Green27RepairAudit.lean'
recorded=json.loads((root/'formal/latest_check/results.json').read_bytes())
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(src)==recorded['source_sha256']=="7c7c19d3d539099d60906ad403a250b952ce06cc6f906bbf4bacce78f15354b6"
source=src.read_text(encoding='utf8')
assert 'sorryAx' not in source and not re.search(r"\b(?:axiom|sorry|admit|native_decide|implemented_by|unsafe)\b",source)
assert sorted(re.findall(r'^import (\S+)',source,re.M))==recorded['imports']
assert all(s.startswith('Mathlib.') for s in recorded['imports'])
version=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.32.0-rc1' in version and 'b4812ae53eea93439ad5dce5a5c26591c31cb697' in version
path=packages/'mathlib/.git/HEAD'
if path.is_file() and not path.read_text().strip().startswith("ref:"):
    rev=path.read_text().strip()
else:
    rev=subprocess.check_output(['git','-C',str(packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
assert rev==recorded['mathlib']=='1082fe00c1d9aef84df818af79102460ba04ff85'
libs=[p/'.lake/build/lib/lean' for p in sorted(packages.iterdir()) if (p/'.lake/build/lib/lean').is_dir()]
assert libs and all(not (p/'Green27RepairAudit.olean').exists() for p in libs)
print(version,rev,flush=True)
print("source SHA256",digest(src),flush=True)
audit=root/'formal/ChaptersReview.lean'
# The author revision and the archived proof inputs have distinct digests.
import zipfile
bundle=root/'Green27_Whole_Lean.zip'
assert digest(bundle)=='a9f5ef00fa8ea541d152452166fdd367870410c41fbd14c514c3d6ff89b5612b'
with zipfile.ZipFile(bundle) as saved:
    for title,signature in recorded['manuscripts'].items():
        assert hashlib.sha256(saved.read(title)).hexdigest()==signature
        assert digest(root/title)=='846fa335ac1cd49edb955bddbbf2047cc32c351746a9e5b348af11f9defae8fa'
print('Current manuscript and archived proof inputs matched',flush=True)
assert recorded['exit_codes']==[0,0]
extra=root/'output/Green27NewChapters.lean'
folder=root/'formal/chapters_final'
r=json.loads((folder/'results.json').read_bytes())
assert digest(extra)==r["source_sha256"]
assert digest(src)==r["base_sha256"] and r['exit_codes']==[0,0]
assert r['mathlib']==rev and r['lean']==recorded['lean']
for name,h in r['inputs'].items():
    assert digest(root/'formal/Green27'/(name+'.lean'))==h
for name in ['build','replay']:
    assert digest(folder/(name+'.log'))==r[name+'_log']
assert 'sorryAx' not in extra.read_text(encoding='utf8')
assert not re.search(r"\b(?:axiom|sorry|admit|native_decide|implemented_by|unsafe)\b",extra.read_text(encoding='utf8'))
def run(d,cmd,local,log):
    env=os.environ.copy()
    env['LEAN_NUM_THREADS']='1'
    env['LEAN_PATH']=os.pathsep.join(map(str,list(local)+libs))
    print('running',log,flush=True)
    with (d/log).open('wb') as out:
        proc=subprocess.run(cmd,env=env,cwd=d,stdout=out,stderr=subprocess.STDOUT)
    t=(d/log).read_text(encoding='utf8')
    if proc.returncode:
        lines=t.splitlines()
        for i,line in enumerate(lines):
            if 'error' in line:print('\n'.join(lines[i:i+7])[:900])
        raise RuntimeError((log,proc.returncode))
    assert 'sorryAx' not in t and "declaration uses 'sorry'" not in t
    return t
from remaining_merge import merge
new=root/'output/Green27Remaining.lean'
review=root/'formal/RemainingReview.lean'
recdir=root/'formal/remaining_check'
one=json.loads((recdir/'Green27Remaining.json').read_bytes())
two=json.loads((recdir/'RemainingReview.json').read_bytes())
code,inputs=merge()
assert inputs==one['inputs']==two['inputs']
assert new.read_bytes()==code.encode('utf8')
assert digest(new)==one['source']
assert digest(review)==two['source']
assert digest(audit)==json.loads((folder/'review.json').read_bytes())['source']
assert [digest(src),digest(extra)]==one['prior']==two['prior']
assert r['manuscripts']==one['manuscripts']==two['manuscripts']
assert one['exit_codes']==two['exit_codes']==[0,0]
for fn,e in [(new,one),(review,two)]:
    for mode in ['build','replay']:
        assert digest(recdir/(fn.stem+'.'+mode))==e[mode]
from whole_merge import merge as merge_whole
whole=root/'output/Green27Rectangle.lean'
final=root/'formal/WholeReview.lean'
last=root/'formal/whole_check'
w1=json.loads((last/'Green27Rectangle.json').read_bytes())
w2=json.loads((last/'WholeReview.json').read_bytes())
s4,inputs4=merge_whole()
assert w1['inputs']==w2['inputs']==inputs4 and s4.encode('utf8')==whole.read_bytes()
assert w1['source']==digest(whole) and w2['source']==digest(final)
assert w1['exit_codes']==w2['exit_codes']==[0,0] and w1['prior']==w2['prior']==one['prior']
assert w1['manuscripts']==w2['manuscripts']==recorded['manuscripts']
for f,rec in [(whole,w1),(final,w2)]:
    for mode in ('build','replay'):
        assert digest(last/(f.stem+'.'+mode))==rec[mode]
lines=(root/'RANDOM REPAIR TREES AND THE LEAST SIZE OF A SET WITH NO UNIQUE SUMS.tex').read_text(encoding='utf8').splitlines()
section=idx=0
claims=[]
for line in lines:
    if line.startswith('\\section{'):
        section+=1
        idx=0
    found=re.match(r'^\\begin\{(theorem|lemma|proposition|corollary|claim|definition|remark)\}',line)
    if found:
        idx+=1
        if found[1] not in ('definition','remark'):
            claims.append(str(section)+'.'+str(idx))
assert section==12
expected={q for q in w2['summary'] if q.startswith('ITEM ')}
assert {q.split()[1] for q in expected}==set(claims)|{'9'}
print('numbered statements',len(claims),'documented lemma checks',len(expected),flush=True)
assert not any((d/(p.stem+'.olean')).exists() for p in (src,extra,new,whole,audit,review,final) for d in libs)
align=root/'formal/ProofAlignment.lean'
wr=json.loads((last/'ProofAlignment.json').read_bytes())
assert wr['source']==digest(align) and wr['inputs']==inputs4 and wr['exit_codes']==[0,0]
for mode in ['build','replay']:
    assert digest(last/('ProofAlignment.'+mode))==wr[mode]
import csv
with (root/'output/Green27_Whole_Index.tsv').open(encoding='utf-8-sig') as f:
    index=list(csv.DictReader(f,delimiter='\t'))
assert {'ITEM '+w['item']+' '+w['declaration']+' OK' for w in index}==expected
def inspect(d,path,local):
    copy=d/path.name
    shutil.copyfile(path,copy)
    obj=copy.with_suffix('.olean')
    out=run(d,[lean,'-j2','-o',obj.name,copy.name],local,path.stem+'.build')
    assert digest(copy)==digest(path)
    print('built',path.name,digest(copy),flush=True)
    if path==src:
        assert "'Green27.Repair.repair_tree' depends on axioms: [propext, Classical.choice, Quot.sound]" in out
    if path==extra:
        for n in r['axiom_checks']:
            assert "'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in out
    if path==audit:
        assert 'REPEATED SUMS AND JOINT TARGET VERIFIED' in out
    if path==align:
        for n in wr['summary']:
            assert "'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in out
    if path==new:
        for n in one['summary']:
            a=re.search("'"+re.escape(n)+"' depends on axioms: "+r"\[([^\]]*)\]",out)
            assert a and all(x.strip() in ('propext','Classical.choice','Quot.sound','') for x in a[1].split(',')),n
    if path==whole:
        for n in w1['summary']:
            a=re.search("'"+re.escape(n)+"' depends on axioms: "+r"\[([^\]]*)\]",out)
            assert a and all(x.strip() in ('propext','Classical.choice','Quot.sound','') for x in a[1].split(',')),n
    if path==final:
        assert "WHOLE REVIEW PASSED" in out
        assert {q for q in out.splitlines() if q.startswith('ITEM ')}==expected
        for l in out.splitlines():
            if l.startswith(('COUNT ','TARGET ','ITEM ','TRACE ','WHOLE ')):print(l,flush=True)
    if path==review:
        assert "REMAINING TARGETS VERIFIED" in out
        for l in out.splitlines():
            if l.startswith(('COUNT ','TARGET ','AXIOMS ','TRACE ','REMAINING ')):print(l,flush=True)
    trace=run(d,[checker,'--verbose',path.stem],[d],path.stem+'.replay')
    assert trace.strip()=='replaying '+path.stem
    print(trace.strip(),'OK',flush=True)
with tempfile.TemporaryDirectory(prefix='green27_replay_') as td:
    d=Path(td)
    inspect(d,src,[])
    for f in [extra,new,whole,audit,review,final,align]:
        inspect(d,f,[d])
print('CLEAN BUILD AND REPLAY PASSED',flush=True)
