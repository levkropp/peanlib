import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
d,q,k,x,y,z,u,v,t=(V(a) for a in ['d','q','k','x','y','z','u','v','t'])
def lt(a,b):return ['lt',a,b]
def su(a):return ['s',a]
def le_from_lt(a,b):
 return mp(lt(a,b),mp(le(a,su(a)),use('le_trans',a,su(a),b),use('le_succ',a)),'hyp')
def contradict_lt_le(a,b):
 # a<b and b≤a
 A=le(a,b);B=le(b,a);N=lt(a,b)
 p=mp(B,mp(A,use('le_antisymm',a,b),'hyp'),'hyp')
 return have(A,le_from_lt(a,b),mp(eq(a,b),mp(N,use('lt_ne',a,b),'hyp'),p))
M=mul(d,q);non=neg(eq(M,0));NQ=neg(eq(q,0))
nq=intro(mp(eq(M,0),'hyp',rw(q,0,'hyp','ring')))
positive_bound=obtain(k,eq(q,su(k)),mp(NQ,use('pred_exists',q),nq),witness(mul(d,k),rw(q,su(k),'hyp','ring')))
bound_f=alls([d,q],imp(non,conj(le(d,M),le(0,add(d,M)))))
bound_p=gens([d,q],intro(both(positive_bound,use('zero_le',add(d,M)))))
# strict magnitude below divisor forces zero.
C=eq(M,0);A=eq(q,0)
case0=rw(q,0,'hyp','ring')
caseN=obtain(k,eq(q,su(k)),mp(neg(A),use('pred_exists',q),'hyp'),
 have(le(d,M),witness(mul(d,k),rw(q,su(k),'hyp','ring')),absurd(contradict_lt_le(M,d))))
pos= intro(by_cases(A,C,case0,caseN))
negcase=intro(have(le(0,add(M,d)),use('zero_le',add(M,d)),absurd(contradict_lt_le(add(M,d),0))))
zero_f=alls([d,q],conj(imp(lt(M,d),C),imp(lt(add(M,d),0),C)))
zero_p=gens([d,q],both(pos,negcase))
# bounded absolute difference of two natural numbers with normalized magnitude.
N=eq(mul(u,v),0);E=eq(add(x,v),add(y,u));F=lt(add(u,v),z)
P=eq(u,0)
# u=0: x+v=y.
E1=eq(add(x,v),y)
pf1=trans(add(y,u),'hyp',rw(u,0,'hyp','ring'))
T1=eq(add(su(y),t),z)
proof1=obtain(t,T1,'hyp',witness(add(x,t),rw(u,0,'hyp',trans(add(su(y),t),rw(y,add(x,v),symm('hyp'),'ring'),'hyp'))))
case1=have(E1,pf1,proof1)
# u≠0 -> v=0 by previously checked zero product lemma in swapped order.
Norm2=eq(mul(v,u),0);pv=mp(neg(P),mp(Norm2,use('signed_nonzero_negative_forces_zero_positive',v,u),'hyp'),'hyp')
E2=eq(add(y,u),x)
pf2=trans(add(x,v),symm('hyp'),rw(v,0,'hyp','ring'))
T2=eq(add(su(x),t),z)
proof2=obtain(t,T2,'hyp',witness(add(y,t),rw(v,0,'hyp',trans(add(su(x),t),rw(x,add(y,u),symm('hyp'),'ring'),'hyp'))))
case2=have(Norm2,trans(mul(u,v),'ring','hyp'),have(eq(v,0),pv,have(E2,pf2,proof2)))
diff_f=alls([x,y,z,u,v],imp(lt(x,z),imp(lt(y,z),imp(N,imp(E,F)))))
diff_p=['library',[['signed_nonzero_negative_forces_zero_positive',lower(tasks['signed_nonzero_negative_forces_zero_positive'][0]),lower(tasks['signed_nonzero_negative_forces_zero_positive'][1])]],lower(gens([x,y,z,u,v],intro(intro(intro(intro(by_cases(P,F,case1,case2)))))))]
out=Path('abs-dvd-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
rows=[]
for name,f,p,kind,normal in [
 ('Int.natAbs_le_of_dvd_ne_zero',lower(bound_f),lower(bound_p),'natbound',False),
 ('Int.le_abs_of_dvd',lower(bound_f),lower(bound_p),'intbound',True),
 ('Int.eq_zero_of_abs_lt_dvd',lower(zero_f),lower(zero_p),'zero',True),
 ('Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs',lower(zero_f),lower(zero_p),'modzero',False),
 ('Int.abs_sub_lt_of_lt_lt',lower(diff_f),diff_p,'diff',True)]:
 id='absdvd_auto_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:16];alias='absdvd_auto_'+name.replace('.','_').lower()
 (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n');(out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,p],separators=(',',':'))+'\n')
 rows.append(dict(source=name,id=id,alias=alias,kind=kind,normal=normal))
(out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'source candidates',len({r['id'] for r in rows}),'pins')
