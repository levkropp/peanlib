import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
m,a,b,q,r,s,t,u,v,z=(V(x) for x in ['m','a','b','q','r','s','t','u','v','z'])
A=eq(a,add(mul(m,q),r));D=eq(mul(a,b),add(mul(m,s),t));R=eq(add(r,u),m);T=eq(add(t,v),m)
E1=eq(add(add(r,b),mul(m,q)),add(add(a,b),mul(m,0)))
E2=eq(add(mul(r,b),mul(m,mul(q,b))),add(mul(a,b),mul(m,0)))
p1=trans(add(add(mul(m,q),r),b),'ring',trans(add(a,b),congr(z,add(z,b),add(mul(m,q),r),a,symm('hyp')),'ring'))
p2=trans(mul(add(mul(m,q),r),b),'ring',trans(mul(a,b),congr(z,mul(z,b),add(mul(m,q),r),a,symm('hyp')),'ring'))
f1=lower(alls([m,a,b,q,r],imp(A,conj(E1,E2))))
proof1=lower(gens([m,a,b,q,r],intro(both(p1,p2))))
L=add(mul(u,b),mul(m,add(s,1)));RR=add(v,mul(m,add(b,mul(q,b))));C=mul(r,b)
W=add(mul(m,b),mul(m,add(s,1)))
lproof=trans(add(mul(add(r,u),b),mul(m,add(s,1))),'ring',congr(z,add(mul(z,b),mul(m,add(s,1))),add(r,u),m,'hyp'))
rproof=trans(add(add(v,mul(m,b)),mul(add(mul(m,q),r),b)),'ring',
 trans(add(add(v,mul(m,b)),mul(a,b)),congr(z,add(add(v,mul(m,b)),mul(z,b)),add(mul(m,q),r),a,symm('hyp')),
 trans(add(add(v,mul(m,b)),add(mul(m,s),t)),congr(z,add(add(v,mul(m,b)),z),mul(a,b),add(mul(m,s),t),'hyp'),
 trans(add(add(t,v),add(mul(m,b),mul(m,s))),'ring',
 trans(add(m,add(mul(m,b),mul(m,s))),congr(z,add(z,add(mul(m,b),mul(m,s))),add(t,v),m,'hyp'),'ring')))))
f2=lower(alls([m,a,b,q,r,s,t,u,v],imp(A,imp(D,imp(R,imp(T,eq(L,RR)))))))
proof2=lower(gens([m,a,b,q,r,s,t,u,v],intro(intro(intro(intro(mp(eq(add(L,C),add(RR,C)),use('add_right_cancel',L,RR,C),trans(W,lproof,symm(rproof)))))))))
w=Path('bitvec-next/auto');p=w/'proposals.json';rows=json.loads(p.read_text())
for F,P,sources in [(f1,proof1,['BitVec.toFin_nsmul','BitVec.toFin_pow']), (f2,proof2,['BitVec.toFin_zsmul'])]:
 id='bvmod_auto_'+hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()[:16]
 (w/'tasks'/(id+'.json')).write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
 (w/'proofs'/(id+'.json')).write_text(json.dumps(['pa',F,P],separators=(',',':'))+'\n')
 for source in sources:rows.append(dict(source=source,id=id,alias='bv_auto_'+source.replace('.','_').lower()))
p.write_text(json.dumps(rows,indent=2)+'\n')
print('2 new pins')
