import sys,json,pathlib,hashlib
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
p,n,u,v,k,q=(V(x) for x in ['p','n','u','v','k','q'])
def lt(a,b):return ['lt',a,b]
def su(a):return ['s',a]
M=add(u,v);N1=neg(eq(M,0));N2=neg(eq(p,n))
Norm=eq(mul(u,v),0);E=eq(add(p,v),add(n,u))
# From raw equal coordinates, normalized coordinates must coincide and be zero.
E2=eq(add(n,v),add(n,u))
pfE2=trans(add(p,v),rw(n,p,symm('hyp'),'rfl'),'hyp')
VU=eq(v,u);pfVU=mp(E2,use('add_left_cancel',v,u,n),'hyp')
NU=neg(eq(u,0));NV=neg(eq(v,0))
noV=intro(mp(eq(u,0),'hyp',trans(v,symm('hyp'),'hyp')))
zeroU=dne(intro(have(NV,noV,mp(eq(u,0),'hyp',mp(NV,mp(Norm,use('signed_nonzero_negative_forces_zero_positive',u,v),'hyp'),'hyp')))))
zeroV=trans(u,'hyp','hyp')
sum0=rw(u,0,'hyp',rw(v,0,'hyp','ring'))
forward=intro(intro(have(E2,pfE2,have(VU,pfVU,have(eq(u,0),zeroU,have(eq(v,0),zeroV,mp(eq(M,0),'hyp',sum0)))))))
# A zero normalized magnitude makes both coordinates zero and implies P=N.
eqv0=mp(eq(M,0),use('sum_eq_zero',u,v),'hyp')
equ0=mp(eq(add(v,u),0),use('sum_eq_zero',v,u),trans(M,'ring','hyp'))
pn=trans(add(p,v),rw(v,0,'hyp','ring'),trans(add(n,u),'hyp',rw(u,0,'hyp','ring')))
backward=intro(intro(have(eq(v,0),eqv0,have(eq(u,0),equ0,mp(eq(p,n),'hyp',pn)))))
F=['iff',N1,N2];prF=both(forward,backward)
P=lt(0,M);G=['iff',P,N2]
prN1=intro(mp(eq(0,M),mp(P,use('lt_ne',0,M),'hyp'),symm('hyp')))
pg=mp(N1,['left',imp(N2,N1),'hyp'],prN1)
pg2=obtain(k,eq(M,su(k)),mp(N1,use('pred_exists',M),mp(N2,['right',imp(N1,N2),'hyp'],'hyp')),witness(k,trans(su(k),'ring',symm('hyp'))))
# 'iff' syntactic conjunction provides the two implications on context.
pos=both(intro(pg),intro(pg2))
goal=alls([p,n,u,v],imp(Norm,imp(E,conj(F,G))))
pr=gens([p,n,u,v],intro(intro(have(F,prF,both('hyp',pos)))))
subp=['library',[['signed_nonzero_negative_forces_zero_positive',lower(tasks['signed_nonzero_negative_forces_zero_positive'][0]),lower(tasks['signed_nonzero_negative_forces_zero_positive'][1])]],lower(pr)]
# toNat truncation on negative versus nonnegative inputs:
m=p;a=n
P1=lt(a,m);Q1=lt(add(a,0),add(0,m));P2=lt(0,m);Q2=lt(add(0,0),add(su(a),m))
def tr(A,B):
 k=V('gap');_,L,R=A;_,x,y=B
 H=eq(add(su(L),k),R)
 return intro(obtain(k,H,'hyp',witness(k,trans(add(su(L),k),'ring',trans(R,'hyp','ring')))))
posIFF=both(tr(P1,Q1),tr(Q1,P1))
posm=obtain(k,eq(m,su(k)),mp(neg(eq(m,0)),use('pred_exists',m),'hyp'),witness(k,trans(su(k),'ring',symm('hyp'))))
right=both(intro(witness(add(a,m),'ring')),intro(posm))
toNat_f=alls([a,m],imp(neg(eq(m,0)),conj(['iff',P1,Q1],['iff',P2,Q2])))
toNat_p=gens([a,m],intro(both(posIFF,right)))
out=pathlib.Path('abs-sub-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
rows=[]
for name,F,P,kind in [('Int.natAbs_sub_ne_zero_iff',lower(goal),subp,'ne'),('Int.natAbs_sub_pos_iff',lower(goal),subp,'pos'),('Int.toNat_lt_of_ne_zero',lower(toNat_f),lower(toNat_p),'toNat')]:
 id='abssub_auto_'+hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()[:16]
 alias='abssub_auto_'+name.replace('.','_').lower()
 (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
 (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',F,P],separators=(',',':'))+'\n')
 rows.append(dict(source=name,id=id,alias=alias,kind=kind))
(out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'source candidates',len({x['id'] for x in rows}),'pins')
