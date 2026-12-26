from pathlib import Path
import hashlib, re
root=Path(__file__).resolve().parents[1]
directory=root/'formal/whole_check'
files="""RectOrientation RectLocal RectSpread RectBudget RectPacking RectBoxes RectRecovery RectSample RectAbsorb RectSplit RectHigh RectFinish ExactStage ExactResidual ExactEstimates ExactRows ExactBounds ExactEnd RectRecords RectPaper RectChart""".split()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def merge():
    groups=['import Green27NewChapters\n\nset_option maxHeartbeats 1500000\n']
    src={}
    for name in files:
        file=root/'formal/Green27'/(name+'.lean')
        t=file.read_text(encoding='utf-8-sig')
        for dep in re.findall(r'^import (\S+)',t,re.M):
            assert dep=='Green27NewChapters' or dep.removeprefix('Green27.') in src, dep
        t=re.sub(r'^import [^\n]+','',t,flags=re.M).strip()
        groups.append('/- '+name+' -/\nsection\n'+t+'\nend\n')
        src[name]=sha(file)
    s='\n'.join(groups)
    assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by)\b',s)
    return s,src
if __name__=='__main__':
    s,src=merge()
    f=root/'output/Green27Rectangle.lean'
    f.write_bytes(s.encode('utf8'))
    print(sha(f),s.count('\n'),len(src),s.count('#print axioms'))
