from pathlib import Path
import sys,json
p=Path(sys.argv[1]);rows=json.loads((p/'proposals.json').read_text());imports=[];bodies=[]
for r in rows:
 t=(p/f'QuadPort_{r["alias"]}.lean').read_text();a,b=t.split('namespace Peanlib.CheckedQuadPort\n',1);imports+=a.strip().splitlines();bodies+=['namespace Peanlib.CheckedQuadPort\n'+b]
(p/'GroupedPort.lean').write_text('\n'.join(dict.fromkeys(imports))+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n\n'+'\n'.join(bodies));print('grouped ports',len(rows))
