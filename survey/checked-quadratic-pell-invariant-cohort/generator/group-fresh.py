from pathlib import Path
import json,re,sys
p=Path(sys.argv[1]);rows=json.loads((p/'proposals.json').read_text());
for mode in [False,True]:
 group=[r for r in rows if bool(r['rawDeps'])==mode]
 if not group:continue
 imports=[]; blocks=[]
 for r in group:
  file=p/f'QuadFresh_{r["alias"]}.lean';text=file.read_text();imp,body=text.split('open Lean Meta Elab Command\n',1);imports+=imp.strip().splitlines();blocks+=['open Lean Meta Elab Command\n'+body]
 out=p/('GroupedFreshNormalized.lean' if mode else 'GroupedFreshRaw.lean');out.write_text('\n'.join(dict.fromkeys(imports))+'\n\n'+'\n'.join(blocks));print(out.name,len(group))
