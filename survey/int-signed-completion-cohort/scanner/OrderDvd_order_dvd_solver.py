import sys,json,hashlib,itertools
from pathlib import Path
sys.path[:0]=['modeq-next','div-next','div-poly-next','cancel-next','peanlib-public/survey/signed-rational']
from signed_tasks import *
import mod_solver as M
import div_order_solver as D
import div_poly_solver as DP
from scale_lemmas import full as lib
Z=(0,0);ONE=(1,0)
def l(a,b):return ['lt',a,b]
def s(a):return ['s',a]
def X(i,n):return ['var','Int',n-1-i]
def E(op,a,b):return ['op','Int',op,a,b]
def rawcmp(op,a,b):return D.rawcmp(op,a,b)
def gap(F,k):
 op,L,R=F
 return eq(add(s(L) if op=='lt' else L,k),R)
def diff(E):
 _,L,R=E
 return M.pminus(M.poly(L),M.poly(R))
def transfer(F,T,G,vals):
 k=V('kgap')
 E1=gap(F,k);E2=gap(T,k)
 co=M.ideal(M.pminus(diff(E2),diff(E1)),[diff(G)])
 if co is None:raise ValueError('no graph relation')
 return obtain(k,E1,'hyp',witness(k,M.eqproof(E2,[G,E1],[*co,M.cn(1)],vals)))
def scale(op,L,R,f):
 p,n=f
 return [op,add(mul(L,p),mul(R,n)),add(mul(R,p),mul(L,n))]
def signproof(guard,f):
 p,n=f;_,gl,gr=guard
 return rw(n,gl,'ring',rw(p,gr,'ring','hyp'))
def from_q(Q,T,G,vals,f,guard):
 op,L,R=Q;p,n=f;S=scale(op,L,R,f)
 pr=mp(Q,mp(l(n,p),use('signed_'+op+'_scale_forward',p,n,L,R),signproof(guard,f)),'hyp')
 return have(S,pr,transfer(S,T,G,vals))
def to_q(T,Q,G,vals,f,guard):
 op,L,R=Q;p,n=f;S=scale(op,L,R,f)
 pr=mp(S,mp(l(n,p),use('signed_'+op+'_scale_backward',p,n,L,R),signproof(guard,f)),'hyp')
 return have(S,transfer(T,S,G,vals),pr)
def discrete(fromF,toF):
 k=V('kdiscrete')
 E1=gap(fromF,k);E2=gap(toF,k)
 return obtain(k,E1,'hyp',witness(k,trans(E1[1],'ring',trans(E1[2],'hyp','ring'))))
def stable(F,n):return f'(fun h : ¬¬{DP.lp(F,n)} => Decidable.byContradiction h)'
def bridge(F,n):
 op=F[0]
 if op in ('le','lt','eq'):return D.bridge(F,n)
 if op=='dvd':return DP.bridge(F,n)
 if op=='iff':return f'(stableIffBridge {bridge(F[1],n)} {bridge(F[2],n)} {stable(F[1],n)} {stable(F[2],n)})'
 raise ValueError(op)
def create(name,ast):
 _,tys,F=ast;n=len(tys);hyps,concl=D.split(F);q=(V('qp'),V('qn'))
 vs=[(V(f'p{i}'),V(f'n{i}')) for i in range(n)];vars=list(itertools.chain.from_iterable([*vs,q]));vals={str(x):M.vv(x) for x in vars}
 dvd=next(h for h in hyps if h[0]=='dvd');_,divisor,a=dvd
 factor=D.codeE(divisor,vs,{})
 numerator=D.codeE(a,vs,{})
 graph=rawcmp('eq',numerator,D.mul2(factor,q))
 Qle=rawcmp('le',ONE,q);Qlt=rawcmp('lt',Z,q)
 hidx=hyps.index(dvd)
 graphAST=['eq','Int',a,E('mul',divisor,E('div',a,divisor))]
 hg=f'{D.bridge(graphAST,n)}.mpr (edivExact {D.lterm(divisor,n)} {D.lterm(a,n)} h{hidx})'
 guards=[h for h in hyps if h[0]!='dvd'];guardF=[D.cmpF(h,vs,{}) for h in guards]
 if concl[0]=='iff':
  A,B=map(lambda x:D.cmpF(x,vs,{}),concl[1:]);guard=guardF[0]
  forward=intro(have(Qle,to_q(A,Qle,graph,vals,factor,guard),have(Qlt,discrete(Qle,Qlt),from_q(Qlt,B,graph,vals,factor,guard))))
  backward=intro(have(Qlt,to_q(B,Qlt,graph,vals,factor,guard),have(Qle,discrete(Qlt,Qle),from_q(Qle,A,graph,vals,factor,guard))))
  goal=['iff',A,B];pr=both(forward,backward)
 else:
  A,B=guardF;target=D.cmpF(concl,vs,{})
  # derive divisor positivity from nonnegative x and x<divisor. The equality
  # of the sign-gap sums reduces by graph-free additive balancing.
  guard=rawcmp('lt',Z,factor);k,t=V('gapa'),V('gapb')
  Ea=gap(A,k);Eb=gap(B,t);T=gap(guard,add(k,t))
  # target equality follows from sum of the two premise equalities
  co=M.ideal(diff(T),[diff(Ea),diff(Eb)]);assert co is not None
  v2={**vals,str(k):M.vv(k),str(t):M.vv(t)}
  guardproof=obtain(k,Ea,'hyp',obtain(t,Eb,'hyp',witness(add(k,t),M.eqproof(T,[Ea,Eb],co,v2))))
  Q0=rawcmp('le',Z,q);Q1=rawcmp('lt',q,ONE)
  # Q: q≥0 and q<1 imply the raw q coordinates coincide.
  u,v=V('qgap0'),V('qgap1');E0=gap(Q0,u);E1=gap(Q1,v)
  p,m=q
  H=eq(add(u,v),0);co=M.ideal(diff(H),[diff(E0),diff(E1)])
  assert co is not None
  v3={**vals,str(u):M.vv(u),str(v):M.vv(v)}
  qzero=rawcmp('eq',q,Z)
  h0=M.eqproof(H,[E0,E1],co,v3)
  Eu=eq(u,0)
  eu=mp(eq(add(v,u),0),use('sum_eq_zero',v,u),trans(add(u,v),'ring','hyp'))
  # qzero follows from E0 and u=0, via ordinary ring certificate
  co2=M.ideal(diff(qzero),[diff(E0),diff(Eu)]);assert co2 is not None
  qproof=trans(E0[2],'ring',trans(E0[1],symm('hyp'),rw(u,0,'hyp','ring')))
  qpf=obtain(u,E0,'hyp',obtain(v,E1,'hyp',have(H,h0,have(Eu,eu,qproof))))
  co3=M.ideal(diff(target),[diff(graph),diff(qzero)]);assert co3 is not None
  goal=target
  pr=have(guard,guardproof,have(Q0,to_q(A,Q0,graph,vals,factor,guard),have(Q1,to_q(B,Q1,graph,vals,factor,guard),have(qzero,qpf,M.eqproof(target,[graph,qzero],co3,vals)))))
 for A in reversed([*guardF,graph]):goal=imp(A,goal);pr=intro(pr)
 g=lower(alls(vars,goal));proof=['library',lib,lower(gens(vars,pr))]
 params=' '.join(f'(x{i}:Int)' for i in range(n))
 args=' '.join(f'(encode x{i}).pos (encode x{i}).neg' for i in range(n))
 qt=D.lterm(E('div',a,divisor),n);args+=f' (encode {qt}).pos (encode {qt}).neg'
 prem=' '.join('('+bridge(H,n)+'.mpr h'+str(hyps.index(H))+')' for H in guards)+' ('+hg+')'
 alias='order_dvd_'+name.replace('.','_').lower()
 id='order_dvd_'+hashlib.sha256(json.dumps(g,separators=(',',':')).encode()).hexdigest()[:16]
 theorem=f'theorem {alias} {params} : {DP.lp(F,n)} := by\n  intro '+ ' '.join('h'+str(i) for i in range(len(hyps)))+f'\n  exact {bridge(concl,n)}.mp (Replay_{id}.exportedNegative {args} {prem})'
 return dict(source=name,id=id,alias=alias,theorem=theorem,ast=ast),g,proof
def main():
 out=Path('order-dvd-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 names={'Int.eq_zero_of_dvd_of_nonneg_of_lt','Int.le_iff_pos_of_dvd','Int.le_add_iff_lt_of_dvd_sub'};rows=[]
 for line in open('signed-wide/recognized.ndjson'):
  name,ast=json.loads(line)
  if name not in names:continue
  r,g,p=create(name,ast);i=r['id']
  (out/'tasks'/(i+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
  (out/'proofs'/(i+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
  rows.append(r)
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
 print(len(rows),'proposed')
if __name__=='__main__':main()
