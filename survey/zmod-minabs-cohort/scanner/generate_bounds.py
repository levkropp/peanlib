import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
m,q,r,a,k,e,t,z=(V(x) for x in ['m','q','r','a','k','e','t','z'])
def su(a):return ['s',a]
def lt(a,b):return ['lt',a,b]
A=eq(m,add(mul(2,q),r));B=eq(add(a,k),m);C=lt(r,2)
U=add(mul(2,e),r)
T=eq(m,add(mul(2,a),U))
pT=trans(add(mul(2,q),r),'hyp',trans(add(mul(2,add(a,e)),r),congr(z,add(mul(2,z),r),q,add(a,e),symm('hyp')),'ring'))
K=eq(k,add(a,U));Kplus=eq(add(a,k),add(a,add(a,U)))
pKplus=trans(m,'hyp',trans(add(mul(2,a),U),'hyp','ring'))
pK=mp(Kplus,use('add_left_cancel',k,add(a,U),a),'hyp')
positive=obtain(e,eq(add(a,e),q),'hyp',have(T,pT,have(Kplus,pKplus,have(K,pK,both(witness(U,symm('hyp')),witness(U,symm('hyp')))))))
# negative branch: obtain t with r+1+t=2 and prove r+t=1.
R=eq(add(r,t),1);Rplus=eq(add(add(r,t),1),add(1,1))
pRplus=trans(add(su(r),t),'ring',trans(2,'hyp','ring'))
pR=mp(Rplus,use('add_right_cancel',add(r,t),1,1),'hyp')
E=eq(add(su(q),e),a);I=eq(add(add(k,e),t),q);Q=add(q,1)
Iplus=eq(add(add(add(k,e),t),Q),add(q,Q))
pIplus=trans(add(add(su(q),e),add(k,t)),'ring',
 trans(add(a,add(k,t)),congr(z,add(z,add(k,t)),add(su(q),e),a,'hyp'),
 trans(add(add(a,k),t),'ring',
 trans(add(m,t),congr(z,add(z,t),add(a,k),m,'hyp'),
 trans(add(add(mul(2,q),r),t),congr(z,add(z,t),m,add(mul(2,q),r),'hyp'),
 trans(add(mul(2,q),add(r,t)),'ring',
 trans(add(mul(2,q),1),congr(z,add(mul(2,q),z),add(r,t),1,'hyp'),'ring')))))))
pI=mp(Iplus,use('add_right_cancel',add(add(k,e),t),q,Q),'hyp')
W=add(mul(2,e),t);L=add(su(mul(2,k)),W)
pL=trans(add(add(mul(2,k),1),W),'ring',
 trans(add(add(mul(2,k),add(r,t)),W),congr(z,add(add(mul(2,k),z),W),1,add(r,t),symm('hyp')),
 trans(add(mul(2,add(add(k,e),t)),r),'ring',
 trans(add(mul(2,q),r),congr(z,add(mul(2,z),r),add(add(k,e),t),q,'hyp'),symm('hyp')))))
negative=obtain(t,eq(add(su(r),t),2),'hyp',have(Rplus,pRplus,have(R,pR,obtain(e,E,'hyp',have(Iplus,pIplus,have(I,pI,both(witness(add(e,t),trans(add(add(k,e),t),'ring','hyp')),witness(W,pL))))))))
f=lower(alls([m,q,r,a,k],imp(A,imp(B,imp(C,conj(imp(le(a,q),conj(le(a,k),le(mul(2,a),m))),imp(lt(q,a),conj(le(k,q),lt(mul(2,k),m)))))))))
p=lower(gens([m,q,r,a,k],intro(intro(intro(both(intro(positive),intro(negative)))))))
w=Path('zmod-minabs-next/auto');id='zminbound_auto_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:16];(w/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n');(w/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,p],separators=(',',':'))+'\n');(w/'proposals.json').write_text(json.dumps([dict(id=id)],indent=2)+'\n');print(id)
