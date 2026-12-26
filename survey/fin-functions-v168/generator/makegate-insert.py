from pathlib import Path
import re,json
s=Path('FinInsertFold.lean').read_text('utf-8');names=re.findall(r'theorem exact_([^ ]+) ',s)
template=Path('../anti-divisor-fold-build/Fresh_exactAntiProd.lean').read_text('utf-8');header,body=template.split('run_cmd',1);header=header.replace('import AntidiagonalDivisorFoldExact','import FinInsertFold\nimport Mathlib.Algebra.BigOperators.Fin');body='run_cmd'+body
out=header;rows=[]
for n in names:
 src='List.'+n.removeprefix('List_') if n.startswith('List_') else '_private.Mathlib.Algebra.BigOperators.Fin.0.Fin.'+n if n.endswith('insertNth_go') else 'Fin.'+n
 rows.append([src,n]);b=body.replace('Nat.prod_divisorsAntidiagonal',src).replace('Peanlib.AntidiagonalDivisorFold.exactAntiProd','Peanlib.FinInsertFold.exact_'+n)+'\n'
 if src.startswith('_private.'):
  name='(Name.str (Name.str (Name.num `_private.Mathlib.Algebra.BigOperators.Fin 0) '+json.dumps('Fin')+') '+json.dumps(n)+')'
  b=b.replace('let src := `'+src,'let source := '+name+'\n  unless source.toString == '+json.dumps(src)+' do throwError '+json.dumps('source name mismatch')).replace('let dst :=','let proof :=')
  b=re.sub(r'\bsrc\b','source',b);b=re.sub(r'\bdst\b','proof',b)
 out+=b
Path('GroupInsertFresh.lean').write_text(out,'utf-8');Path('insert-candidates.json').write_text(json.dumps(rows),'utf-8');print(len(rows))