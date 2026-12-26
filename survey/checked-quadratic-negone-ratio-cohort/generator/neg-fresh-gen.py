from pathlib import Path
import re,json,sys
p=Path(__file__).parent;module=sys.argv[1];ratio='Ratio' in module;s=(p/(module+'.audit.txt')).read_text();rows=[]
for name,theorem,raw in re.findall(r'EXACT_OK (\S+) (\S+) RAW_DEPS \[([^\]]*)\]',s,re.M):rows.append(dict(source=name,theorem=theorem,deps=[a.strip() for a in raw.split(',')]))
assert len(rows)==2,rows
base=(p/'fresh-template.txt').read_text().replace('import QuadraticExact','import '+module)
extra='`QuadraticNegOneLinked.paProof,`Peanlib.QuadraticNegOneFormal.fullDerivation'
if ratio:extra+=',`QuadraticNegRatioLinked.paProof,`Peanlib.QuadraticNegRatioFormal.fullDerivation'
base=base.replace('`Peanlib.QuadraticLinks.fullDerivation]', '`Peanlib.QuadraticLinks.fullDerivation,'+extra+']')
new_export='Peanlib.QuadraticNegRatioFormal.exportedNegative' if ratio else 'Peanlib.QuadraticNegOneFormal.exportedNegative'
base=base.replace('unless clean.value.getUsedConstants.contains `Peanlib.QuadraticLinks.exportedNegative do throwError "direct negative PA export missing"','unless clean.value.getUsedConstants.contains `Peanlib.QuadraticLinks.exportedNegative do throwError "direct prior negative PA export missing"\n  unless clean.value.getUsedConstants.contains `'+new_export+' do throwError "direct new formal PA export missing"')
header,block=base.split('run_cmd liftTermElabM do',1);out=header
for r in rows:
 b=block.replace('`ZMod.pow_card','`'+r['source']).replace('`Peanlib.SignedFLT.zmod_flt','`'+r['theorem']).replace('#[`propext,`Quot.sound,`Classical.choice]','#[%s]'%','.join('`'+d for d in r['deps']));out+='run_cmd liftTermElabM do'+b
(p/(module+'Fresh.lean')).write_text(out);(p/(module+'Rows.json')).write_text(json.dumps(rows,indent=2));print(rows)
