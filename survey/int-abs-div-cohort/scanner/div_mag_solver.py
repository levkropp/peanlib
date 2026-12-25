import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
k,q,r,u,t=(V(a) for a in ['k','q','r','u','t'])
def su(a):return ['s',a]
def lt(a,b):return ['lt',a,b]
d=su(k); n=add(mul(d,q),r)
def le_from_lt(a,b):
 return mp(lt(a,b),mp(le(a,su(a)),use('le_trans',a,su(a),b),use('le_succ',a)),'hyp')
def contradict_lt_le(a,b):
 A=le(a,b);B=le(b,a);N=lt(a,b)
 p=mp(B,mp(A,use('le_antisymm',a,b),'hyp'),'hyp')
 return have(A,le_from_lt(a,b),mp(eq(a,b),mp(N,use('lt_ne',a,b),'hyp'),p))
B=le(q,n); Z=eq(q,0)
P=witness(add(mul(k,q),r),'ring')
caseN=obtain(u,eq(q,su(u)),mp(neg(Z),use('pred_exists',q),'hyp'),
 have(le(d,n),witness(add(mul(d,u),r),rw(q,su(u),'hyp','ring')),absurd(contradict_lt_le(n,d))))
f=lower(alls([k,q,r],conj(B,imp(lt(n,d),Z))))
p=lower(gens([k,q,r],both(P,intro(by_cases(Z,Z,'hyp',caseN)))))
out=Path('abs-div-next/auto')
for x in ['tasks','proofs']: (out/x).mkdir(exist_ok=True)
id='absdiv_auto_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:16]
(out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n')
(out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,p],separators=(',',':'))+'\n')
rows=[]
for name in ['Int.ediv_eq_zero_of_lt_abs','Int.abs_ediv_le_abs']:
 alias='absdiv_auto_'+name.replace('.','_').lower()
 rows.append(dict(source=name,id=id,alias=alias,normal=True))
(out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
print(id)
