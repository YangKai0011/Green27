"""Inline the new sections in dependency order. Only the previous standalone proof and Mathlib are imported."""
from pathlib import Path
import json,re,hashlib
F=Path(__file__).resolve().parent
root=F.parent
srcdir=F/'Green27'
folder=F/'chapters_final'
folder.mkdir(exist_ok=True)
modules="""FineRank FineCover FineLift FineRows FineDual FineGrowth FinePrime FineGroup RichPrune LayerBase LayerDiff LayerDeficit RichChoose RichFrame RichTable RichGrowth RichTail RichProfile RichBalanced RichHom LayerProjection""".split()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def merge():
    seen=set()
    bodies=[]
    libraries=set()
    for m in modules:
        name="Green27."+m
        t=(srcdir/(m+'.lean')).read_text(encoding='utf8')
        for d in re.findall(r"^import\s+(\S+)",t,re.M):
            if d.startswith("Mathlib.") or d=="Green27RepairAudit":
                libraries.add(d)
            else:
                assert d in seen,(m,d)
        seen.add(name)
        t=re.sub(r"^import\s+\S+[^\n]*","",t,flags=re.M).strip()
        bodies.append(f"/- {name} -/\nsection\n"+t+"\nend\n")
    code=''.join('import '+l+'\n' for l in sorted(libraries))+'\nset_option maxHeartbeats 1500000\n\n'+'\n'.join(bodies)
    assert 'sorryAx' not in code and not re.search(r"\b(?:axiom|sorry|admit|native_decide|implemented_by|unsafe)\b",code)
    src=root/'output/Green27NewChapters.lean'
    src.write_bytes(code.encode('utf8'))
    print(src.name,sha(src),code.count('\n'),flush=True)
    return src
if __name__=='__main__':merge()
