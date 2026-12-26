from pathlib import Path
import re,json
s=Path('FinAltFold.lean').read_text('utf-8');names=re.findall(r'theorem exact_([^ ]+) ',s)
template=Path('../anti-divisor-fold-build/Fresh_exactAntiProd.lean').read_text('utf-8');header,body=template.split('run_cmd',1);header=header.replace('import AntidiagonalDivisorFoldExact','import FinAltFold\nimport Mathlib.Algebra.BigOperators.Fin');body='run_cmd'+body
out=header
for n in names:
 out+=body.replace('Nat.prod_divisorsAntidiagonal','Fin.'+n).replace('Peanlib.AntidiagonalDivisorFold.exactAntiProd','Peanlib.FinAltFold.exact_'+n)+'\n'
Path('GroupAltFresh.lean').write_text(out,'utf-8');Path('alt-candidates.json').write_text(json.dumps(names),'utf-8');print(len(names))