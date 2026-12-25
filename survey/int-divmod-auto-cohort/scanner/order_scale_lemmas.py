import sys,json
sys.path.insert(0,'peanlib-public/survey/signed-rational')
sys.path.insert(0,'cancel-next')
from signed_tasks import *
from cancel_lemma import f as cancel_f,pf as cancel_pf
p,n,a,b,k,h=(V(s) for s in ('p','n','a','b','k','h'))
def lt(a,b):return ['lt',a,b]
sk=['s',k];sp=['s',p]
C=add(mul(a,p),mul(b,n));D=add(mul(b,p),mul(a,n))
P=lt(n,p);F=le(a,b);G=le(C,D)
K=add(mul(a,n),mul(b,n));L=add(mul(a,sk),K);R=add(mul(b,sk),K)
gap=eq(add(n,sk),p)
# strict order is gap at successor n, not n+successor k. Convert by a ring equality.
origGap=eq(add(['s',n],k),p)
def obtain_gap(body):
 return obtain(k,origGap,'hyp',have(gap,trans(add(['s',n],k),'ring','hyp'),body))
hf=eq(add(a,h),b)
pr_forward=witness(mul(h,sk),rw(p,add(n,sk),symm('hyp'),rw(b,add(a,h),symm('hyp'),'ring')))
forward=gens([p,n,a,b],intro(intro(obtain_gap(obtain(h,hf,'hyp',pr_forward)))))
T=le(L,R);T2=le(mul(a,sk),mul(b,sk));eqL=eq(L,C);eqR=eq(R,D)
pr_backward=have(T2,mp(T,use('add_le_cancel',mul(a,sk),mul(b,sk),K),'hyp'),mp(T2,use('mul_le_cancel_pos',a,b,k),'hyp'))
pr_backward=have(T,rw(L,C,'hyp',rw(R,D,'hyp','hyp')),pr_backward)
pr_backward=have(eqL,rw(p,add(n,sk),symm('hyp'),'ring'),have(eqR,rw(p,add(n,sk),symm('hyp'),'ring'),pr_backward))
backward=gens([p,n,a,b],intro(intro(obtain_gap(pr_backward))))
lf=alls([p,n,a,b],imp(P,imp(F,G)))
lb=alls([p,n,a,b],imp(P,imp(G,F)))
def lt_to_le(a,b,d):
 return mp(lt(a,b),mp(le(a,['s',a]),use('le_trans',a,['s',a],b),use('le_succ',a)),d)
# strict forward: positivity makes p≠n, yielding cancellation of any transformed equality.
NA=neg(eq(a,b));NC=neg(eq(C,D));NP=neg(eq(p,n))
Npos=intro(mp(eq(n,p),mp(P,use('lt_ne',n,p),'hyp'),symm('hyp')))
Dle=mp(F,mp(P,use('signed_le_scale_forward',p,n,a,b),'hyp'),lt_to_le(a,b,'hyp'))
Ccancel=mp(eq(C,D),mp(NP,use('signed_factor_cancel',p,n,a,b),'hyp'),'hyp')
Nout=intro(mp(eq(a,b),mp(lt(a,b),use('lt_ne',a,b),'hyp'),Ccancel))
strictf=gens([p,n,a,b],intro(intro(have(NP,Npos,have(G,Dle,mp(NC,mp(G,use('lt_of_le_ne',C,D),'hyp'),Nout))))))
strictb=gens([p,n,a,b],intro(intro(have(F,mp(G,mp(P,use('signed_le_scale_backward',p,n,a,b),'hyp'),lt_to_le(C,D,'hyp')),
    mp(NA,mp(F,use('lt_of_le_ne',a,b),'hyp'),intro(mp(eq(C,D),mp(lt(C,D),use('lt_ne',C,D),'hyp'),rw(a,b,'hyp','ring'))))))))
lft=alls([p,n,a,b],imp(P,imp(lt(a,b),lt(C,D))))
lbt=alls([p,n,a,b],imp(P,imp(lt(C,D),lt(a,b))))
lib=[['signed_factor_cancel',lower(cancel_f),lower(cancel_pf)],['signed_le_scale_forward',lower(lf),lower(forward)],['signed_le_scale_backward',lower(lb),lower(backward)]]
full=lib+[['signed_lt_scale_forward',lower(lft),lower(strictf)],['signed_lt_scale_backward',lower(lbt),lower(strictb)]]
if __name__=='__main__':
 from pathlib import Path
 for i,(id,F,pr) in enumerate(full):
  Path('div-next/'+id+'.task.json').write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
  proof=pr if i<3 else ['library',lib,pr]
  Path('div-next/'+id+'.proof.json').write_text(json.dumps(['pa',F,proof],separators=(',',':'))+'\n')
