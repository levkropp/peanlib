# Reproduce module namespace isolation from the published stock-L ean Rat floor support.
# Usage: python isolate.py /path/to/peanlib/survey/nnrat-complete-v10 /path/to/output
from pathlib import Path
import re,sys
source=Path(sys.argv[1]);dest=Path(sys.argv[2]);dest.mkdir(parents=True,exist_ok=True)
allmods={p.stem:p for p in source.glob('*.lean')};mods=[]
def visit(n):
    if n in allmods and n not in mods:
        for dep in re.findall(r'^import (\S+)',allmods[n].read_text(),re.M):visit(dep)
        mods.append(n)
visit('RatFloorSupport')
rename={n:'IntervalRat'+n for n in mods}
ns={'Peanlib.Compare':'Peanlib.IntervalRatCompare','Peanlib.SubgraphSupport':'Peanlib.IntervalRatSubgraphSupport','Peanlib.SignedEncoding':'Peanlib.IntervalRatSignedEncoding','Peanlib.SignedCongr':'Peanlib.IntervalRatSignedCongr','Peanlib.SignedDiv':'Peanlib.IntervalRatSignedDiv'}
for name in mods:
    s=allmods[name].read_text()
    s=re.sub(r'^(import )([A-Za-z0-9_]+)$',lambda m:m.group(1)+rename.get(m.group(2),m.group(2)),s,flags=re.M)
    for a,b in ns.items():s=s.replace(a,b)
    s=s.replace('Peanis.Analysis.Difference','Peanis.Analysis.IntervalRatDifference')
    s=re.sub(r'\bDifference\.', 'IntervalRatDifference.',s)
    (dest/(rename[name]+'.lean')).write_text(s)
ev=source/'evidence/ratfloor_a762bd4a81626b0f'
s=(ev/'Replay.lean').read_text();s=s[s.index('\nnamespace Replay\n')+1:]
s='import IntMoreReplays\n\n'+s.replace('namespace Replay\n','namespace IntervalRatFloorReplay\n').replace('end Replay\n','end IntervalRatFloorReplay\n').replace('Replay.','IntervalRatFloorReplay.')
(dest/'IntervalRatFloorReplay.lean').write_text(s)
s=(ev/'Arithmetic.lean').read_text().replace('import Replay','import IntervalRatFloorReplay').replace('namespace Replay','namespace IntervalRatFloorReplay').replace('end Replay','end IntervalRatFloorReplay').replace('Replay.','IntervalRatFloorReplay.').replace('Peanlib.Arithmetic','Peanlib.IntervalRatArithmetic')
(dest/'IntervalRatFloorArithmetic.lean').write_text(s)
(dest/'build-order.txt').write_text('\n'.join(rename[n] for n in mods)+'\nIntervalRatFloorReplay\nIntervalRatFloorArithmetic\n')
