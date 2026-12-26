from pathlib import Path
import re,json
s=Path('FinIntervalFold.lean').read_text('utf-8');names=re.findall(r'theorem exact_([^ ]+) ',s)
template=Path('../anti-divisor-fold-build/Fresh_exactAntiProd.lean').read_text('utf-8');header,body=template.split('run_cmd',1);header=header.replace('import AntidiagonalDivisorFoldExact','import FinIntervalFold\nimport Mathlib.Algebra.BigOperators.Fin');body='run_cmd'+body
out=header
for n in names:
 out+=body.replace('Nat.prod_divisorsAntidiagonal','Fin.'+n).replace('Peanlib.AntidiagonalDivisorFold.exactAntiProd','Peanlib.FinIntervalFold.exact_'+n)+'\n'
Path('GroupIntervalFresh.lean').write_text(out,'utf-8');Path('interval-candidates.json').write_text(json.dumps(names),'utf-8');print(len(names))