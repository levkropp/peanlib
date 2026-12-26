from pathlib import Path
import re,json
p=Path(__file__).parent;s=(p/'QuadraticExact.audit.txt').read_text();rows=[]
for name,theorem,raw in re.findall(r'EXACT_OK (\S+) (\S+) RAW_DEPS \[([^\]]*)\]',s,re.M):rows.append(dict(source=name,theorem=theorem,deps=[a.strip() for a in raw.split(',')]))
assert len(rows)==3,rows
base=(p/'fresh-template.txt').read_text();header,block=base.split('run_cmd liftTermElabM do',1);out=header
for r in rows:
 b=block.replace('`ZMod.pow_card','`'+r['source']).replace('`Peanlib.SignedFLT.zmod_flt','`'+r['theorem']).replace('#[`propext,`Quot.sound,`Classical.choice]','#[%s]'%','.join('`'+d for d in r['deps']));out+='run_cmd liftTermElabM do'+b
(p/'GroupedFreshNormalized.lean').write_text(out);(p/'rows.json').write_text(json.dumps(rows,indent=2));print(rows)
