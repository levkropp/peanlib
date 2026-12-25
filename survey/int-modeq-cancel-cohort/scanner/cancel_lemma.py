import sys,json
sys.path.insert(0,'peanlib-public/survey/signed-rational')
from signed_tasks import *
p,n,a,b,k,t=(V(s) for s in ('p','n','a','b','k','t'))
NZ=neg(eq(p,n));E=eq(add(mul(a,p),mul(b,n)),add(mul(b,p),mul(a,n)));G=eq(a,b)

def branch(low,high,x,y,swap):
 h=eq(add(low,k),high)
 NN=neg(eq(low,high));Nk=neg(eq(k,0))
 # if k=0, p+k=n collapses to p=n, contradicting nonzero difference
 noK=intro(mp(eq(low,high),'hyp',trans(add(low,k),rw(k,0,'hyp','ring'),'hyp')))
 tEq=eq(k,['s',t]);st=['s',t]
 H=eq(add(low,st),high);prH=rw(st,k,symm('hyp'),'hyp')
 K=add(mul(x,low),mul(y,low));L=mul(y,st);R=mul(x,st)
 F=eq(add(L,K),add(R,K))
 M=add(mul(x,low),mul(y,add(low,st)));M2=add(mul(y,low),mul(x,add(low,st)))
 E2=eq(add(mul(x,low),mul(y,high)),add(mul(y,low),mul(x,high)))
 pf=trans(M,'ring',trans(M2,rw(add(low,st),high,'hyp','hyp'),'ring'))
 cancel=mp(F,use('add_right_cancel',L,R,K),'hyp')
 final=mp(eq(L,R),use('mul_cancel_pos',y,x,t),cancel)
 if not swap:final=symm(final)
 inner=have(H,prH,have(F,pf,final))
 body=obtain(k,h,'hyp',have(Nk,noK,obtain(t,tEq,mp(Nk,use('pred_exists',k),'hyp'),inner)))
 if swap:
  pE=trans(E[1],'ring',trans(E[2],'hyp','ring'))
  pN=intro(mp(eq(p,n),'hyp',symm('hyp')))
  body=have(NN,pN,have(E2,pE,body))
 return body

A=le(p,n);B=le(n,p)
pf=gens([p,n,a,b],intro(intro(by_cases(A,G,branch(p,n,a,b,False),have(B,mp(neg(A),use('le_of_not_le',p,n),'hyp'),branch(n,p,b,a,True))))))
f=alls([p,n,a,b],imp(NZ,imp(E,G)))
from pathlib import Path
if __name__=='__main__':
 Path('cancel-next/task.json').write_text(json.dumps(['pa',lower(f),'?'],separators=(',',':'))+'\n')
 Path('cancel-next/proof.json').write_text(json.dumps(['pa',lower(f),lower(pf)],separators=(',',':'))+'\n')
