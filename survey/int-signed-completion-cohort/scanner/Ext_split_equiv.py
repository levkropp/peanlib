import sys,json
from pathlib import Path
sys.path.insert(0,'peanlib-public/survey/signed-rational')
from signed_tasks import *
m,a,b,r,s,k,t=(V(x) for x in ['m','a','b','r','s','k','t'])
def lt(a,b):return ['lt',a,b]
def succ(a):return ['s',a]
L=add(mul(m,a),r);R=add(mul(m,b),s);E=eq(L,R);AB=eq(a,b);RS=eq(r,s)
def smaller(a,b,r,s):
 # r<m and a<b; explicit positive gap between m*a+r and m*b+s
 e1=eq(add(succ(r),k),m);e2=eq(add(succ(a),t),b)
 lhs=add(mul(m,a),r);rhs=add(mul(m,b),s)
 W=add(add(k,mul(m,t)),s)
 proof=witness(W,rw(b,add(succ(a),t),symm('hyp'),rw(m,add(succ(r),k),symm('hyp'),'ring')))
 return obtain(k,e1,'hyp',obtain(t,e2,'hyp',proof))
NAB=neg(AB);P=le(a,b)
fwd=mp(NAB,mp(P,use('lt_of_le_ne',a,b),'hyp'),'hyp')
ineq=lt(L,R)
contr1=have(lt(a,b),fwd,have(ineq,smaller(a,b,r,s),mp(E,mp(ineq,use('lt_ne',L,R),'hyp'),'hyp')))
Q=le(b,a);NBA=neg(eq(b,a))
nba=intro(mp(AB,'hyp',symm('hyp')))
rev=mp(NBA,mp(Q,use('lt_of_le_ne',b,a),'hyp'),'hyp')
ineq2=lt(R,L)
contr2=have(Q,mp(neg(P),use('le_of_not_le',a,b),'hyp'),have(NBA,nba,have(lt(b,a),rev,
  have(ineq2,smaller(b,a,s,r),mp(eq(R,L),mp(ineq2,use('lt_ne',R,L),'hyp'),symm('hyp'))))))
abproof=dne(intro(by_cases(P,'bot',contr1,contr2)))
R2=eq(add(mul(m,a),r),add(mul(m,a),s))
# derive adjusted E by rewriting a back to b only in the second side via transitivity
rproof=mp(R2,use('add_left_cancel',r,s,mul(m,a)),trans(R,'hyp',rw(b,a,symm('hyp'),'ring')))
forward=intro(have(AB,abproof,both('hyp',rproof)))
# conjunction antecedent, extract fields by checked projections and rewrite.
A=conj(AB,RS)
backward=intro(have(AB,['left',RS,'hyp'],have(RS,['right',AB,'hyp'],rw(a,b,'hyp',rw(r,s,'hyp','ring')))))
goal=alls([m,a,b,r,s],imp(lt(r,m),imp(lt(s,m),['iff',E,A])))
proof=gens([m,a,b,r,s],intro(intro(both(forward,backward))))
if __name__=='__main__':
 out=Path('ext-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 import hashlib
 F=lower(goal);P=lower(proof);id='divext_auto_'+hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()[:16]
 (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
 (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',F,P],separators=(',',':'))+'\n')
 (out/'id.txt').write_text(id)
