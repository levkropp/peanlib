import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
a,p,b=(V(x) for x in ['a','p','b'])
f=lower(alls([a,p],conj(eq(mul(2,mul(a,p)),mul(a,mul(p,2))),eq(add(a,add(p,0)),add(p,add(a,0))))))
proof=lower(gens([a,p],both('ring','ring')))
w=Path('signed-pow-bit-next/auto');id='sbitpow_auto_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:16]
(w/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n')
(w/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,proof],separators=(',',':'))+'\n')
rs=[]
for s in ['Int.shiftLeft_eq_mul_pow','Int.one_shiftLeft','Int.bit_val','Int.bit_zero']:
 rs.append(dict(source=s,id=id,alias='sbitpow_auto_'+s.replace('.','_').lower()))
(w/'proposals.json').write_text(json.dumps(rs,indent=2)+'\n')
print(id)
