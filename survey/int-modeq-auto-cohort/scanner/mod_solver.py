#!/usr/bin/env python3
"""Linear polynomial-ideal witness synthesis for signed congruence. Untrusted:
   only emitted/replayed PA certificates and exact Lean comparisons earn credit."""
from pathlib import Path
import json,sys,itertools,collections,hashlib,re,time
sys.path[:0]=['peanlib-public/survey/int-auto-sign-cohort/scanner','peanlib-public/survey/signed-rational']
from sign_case_generator import *
from signed_tasks import ex
import sympy as S

def pp(a,b):
 z=collections.Counter()
 for i,c in a.items():
  for j,d in b.items():z[tuple(sorted(i+j))]+=c*d
 return {i:c for i,c in z.items() if c}
def cn(n):return {():n} if n else {}
def vv(n):return {(str(n),):1}
def pminus(x,y):return padd(x,y,-1)
def pdeg(P):return max((len(k) for k in P),default=0)

def formal(E,n):
 op,t,*xs=E
 if op=='var':return vv('x'+str(n-1-xs[0]))
 if op=='const':return cn(xs[0])
 op,*xs=xs
 a=formal(xs[0],n)
 if op=='neg':return pminus({},a)
 if op=='natCast':return a
 if op=='succ':return padd(a,cn(1))
 b=formal(xs[1],n)
 return {'add':padd,'mul':pp,'sub':pminus}[op](a,b)

def code(E,vs):
 op,t,*xs=E
 if op=='var':return vs[len(vs)-1-xs[0]]
 if op=='const':return xs[0],0
 op,*xs=xs
 a,b=code(xs[0],vs)
 if op=='neg':return b,a
 if op=='natCast':return a,b
 if op=='succ':return add(a,1),b
 c,d=code(xs[1],vs)
 if op=='add':return add(a,c),add(b,d)
 if op=='sub':return add(a,d),add(b,c)
 if op=='mul':return add(mul(a,c),mul(b,d)),add(mul(b,c),mul(a,d))
 raise ValueError(op)
def parts(F):
 op,*xs=F
 if op=='modeq':m,a,b=xs;return m,a,b
 if op=='dvd':m,a=xs;return m,a,['const','Int',0]
 if op=='eq':ty,a,b=xs;return None,a,b
 raise ValueError(op)
def equation(F,vs,w=None):
 m,a,b=parts(F);a,b=code(a,vs),code(b,vs)
 if m is not None:
  p,n=code(m,vs);u,v=w
  b=(add(b[0],add(mul(p,u),mul(n,v))),add(b[1],add(mul(n,u),mul(p,v))))
 return eq(add(a[0],b[1]),add(a[1],b[0]))
def difference(F,n,w=None):
 m,a,b=parts(F);P=pminus(formal(a,n),formal(b,n))
 if m is not None and w is not None:P=pminus(P,pp(formal(m,n),vv(w)))
 return P

def formula(F,vs):
 op,*xs=F
 if op in ('modeq','dvd'):
  u,v=V('__u'),V('__v');return ex(u,ex(v,equation(F,vs,(u,v))))
 if op=='eq':return equation(F,vs)
 if op in ('iff','imp','and'):return [op,*[formula(x,vs) for x in xs]]
 if op=='not':return neg(formula(xs[0],vs))
 raise ValueError(op)

def ideal(P,G):
 if not P:return [{} for _ in G]
 if not any(G):return None
 syms=sorted({x for poly in [P,*G] for mon in poly for x in mon})
 maxd=max(pdeg(P),*(pdeg(g) for g in G))
 for deg in range(maxd,maxd+3):
  cols=[];idx=[];ms=set(P)
  for i,g in enumerate(G):
   if not g:continue
   for k in range(max(0,deg-pdeg(g))+1):
    for m in itertools.combinations_with_replacement(syms,k):
     h=pp(g,{m:1});cols.append(h);idx.append((i,m));ms.update(h)
  if len(cols)>600:break
  ms=sorted(ms);M=S.Matrix([[h.get(m,0) for h in cols] for m in ms]);b=S.Matrix([P.get(m,0) for m in ms])
  try:X,params=M.gauss_jordan_solve(b)
  except ValueError:continue
  if params.rows:X=X.subs({p:0 for p in params})
  if any(c.q!=1 for c in X):continue
  res=[{} for _ in G]
  for c,(i,m) in zip(X,idx):
   if c:res[i][m]=int(c)
  if all(abs(c)<256 for h in res for c in h.values()):return res
 return None

def subnat(P,vals):
 result={}
 for mon,c in P.items():
  v=cn(c)
  for x in mon:v=pp(v,vals[x])
  result=padd(result,v)
 return result
def splitpoly(P):
 P1=toterm({m:c for m,c in P.items() if c>0});P2=toterm({m:-c for m,c in P.items() if c<0})
 if P1 is None or P2 is None:raise ValueError('coefficient limit')
 return P1,P2
def sumterm(ts):
 t=0
 for x in ts:t=x if t==0 else add(t,x)
 return t

def eqproof(E,Eqns,C,vals):
 _,L,R=E
 cs=[(e,c) for e,c in zip(Eqns,C) if c]
 if not cs:return 'ring'
 left=[];right=[];corr='ring'
 for (_,a,b),c in cs:
  p,n=splitpoly(subnat(c,vals))
  left.append(add(mul(a,p),mul(b,n)));right.append(add(mul(b,p),mul(a,n)))
  corr=rw(a,b,'hyp',corr) if a!=b else corr
 LL,RR=sumterm(left),sumterm(right);H=eq(LL,RR)
 T=eq(add(L,RR),add(R,RR))
 balance=trans(add(R,LL),'ring',rw(LL,RR,'hyp','rfl')) if LL!=RR else 'ring'
 return have(H,corr,have(T,balance,mp(T,use('add_right_cancel',L,R,RR),'hyp')))

def solve(F,vs,basevals,n,pre=()):
 op,*xs=F
 if op=='imp':
  A,B=xs;at=A[0]
  if at in ('modeq','dvd'):
   k=len(pre);w='w'+str(k);u,v=V('u'+str(k)),V('v'+str(k))
   E=equation(A,vs,(u,v));P=difference(A,n,w)
   vals=dict(basevals);vals[w]=pminus(vv(u),vv(v))
   r=solve(B,vs,vals,n,(*pre,(P,E)))
   return None if r is None else intro(obtain(u,ex(v,E),'hyp',obtain(v,E,'hyp',r)))
  if at=='eq':
   r=solve(B,vs,basevals,n,(*pre,(difference(A,n),equation(A,vs))))
   return None if r is None else intro(r)
  return None
 if op=='iff':
  a,b=xs;z=solve(['imp',a,b],vs,basevals,n,pre);w=solve(['imp',b,a],vs,basevals,n,pre)
  return both(z,w) if z is not None and w is not None else None
 if op in ('eq','modeq','dvd'):
  m,a,b=parts(F);P=difference(F,n);G=[x[0] for x in pre]
  if m is not None:G=[formal(m,n),*G]
  res=ideal(P,G)
  if res is None:return None
  if m is None:return eqproof(equation(F,vs),[x[1] for x in pre],res,basevals)
  wc=splitpoly(subnat(res[0],basevals));E=equation(F,vs,wc)
  pr=eqproof(E,[x[1] for x in pre],res[1:],basevals)
  return witness(wc[0],witness(wc[1],pr))
 return None

def lt(E,n):
 op,t,*xs=E
 if op=='var':return 'x'+str(n-1-xs[0])
 if op=='const':return f'({xs[0]}:Int)'
 op,*xs=xs
 x=lt(xs[0],n)
 if op=='neg':return f'(-{x})'
 if op=='natCast':return f'({x}:Int)'
 y=lt(xs[1],n)
 return f'({x} '+{'add':'+','sub':'-','mul':'*'}[op]+f' {y})'
def lc(E,n):
 op,t,*xs=E
 if op=='var':return f'(encode x{n-1-xs[0]})'
 if op=='const':return f'(natCode {xs[0]})'
 op,*xs=xs;x=lc(xs[0],n)
 if op=='neg':return f'(rawNeg {x})'
 y=lc(xs[1],n)
 if op=='sub':return f'(rawAdd {x} (rawNeg {y}))'
 return f'({"rawAdd" if op=="add" else "rawMul"} {x} {y})'
def lh(E,n):
 op,t,*xs=E
 if op=='var':return f'(decode_encode x{n-1-xs[0]})'
 if op=='const':return f'(natCode_correct {xs[0]})'
 op,*xs=xs;x=lc(xs[0],n);h=lh(xs[0],n)
 if op=='neg':return f'(neg_correct {x} {h})'
 y=lc(xs[1],n);k=lh(xs[1],n)
 if op=='sub':return f'(add_correct {x} (rawNeg {y}) {h} (neg_correct {y} {k}))'
 return f'({"add_correct" if op=="add" else "mul_correct"} {x} {y} {h} {k})'
def lp(F,n):
 op,*xs=F
 if op=='modeq':m,a,b=xs;return f'(Int.ModEq {lt(m,n)} {lt(a,n)} {lt(b,n)})'
 if op=='dvd':m,a=xs;return f'({lt(m,n)} ∣ {lt(a,n)})'
 if op=='eq':ty,a,b=xs;return f'({lt(a,n)} = {lt(b,n)})'
 if op=='not':return f'(¬ {lp(xs[0],n)})'
 return '('+lp(xs[0],n)+{'imp':' → ','iff':' ↔ ','and':' ∧ '}[op]+lp(xs[1],n)+')'
def stable(F,n):
 op,*xs=F
 if op=='modeq':m,a,b=xs;return f'(stableModEq {lt(m,n)} {lt(a,n)} {lt(b,n)})'
 if op=='dvd':m,a=xs;return f'(stableDvd {lt(m,n)} {lt(a,n)})'
 if op=='eq':return f'(fun h : ¬¬{lp(F,n)} => Decidable.byContradiction h)'
 if op=='not':return f'(fun h : ¬¬{lp(F,n)} => fun p => h (fun np => np p))'
 raise ValueError('stable non-atomic')
def bridge(F,n):
 op,*xs=F
 if op=='modeq':
  return f'(modEqBridge {" ".join(lc(x,n) for x in xs)} {" ".join(lh(x,n) for x in xs)})'
 if op=='dvd':
  return f'(dvdBridge {" ".join(lc(x,n) for x in xs)} {" ".join(lh(x,n) for x in xs)})'
 if op=='eq':
  ty,a,b=xs
  return f'(eqBridge {lc(a,n)} {lc(b,n)} {lh(a,n)} {lh(b,n)})'
 if op=='not':return f'(not_congr {bridge(xs[0],n)})'
 if op=='imp':return f'(congrImp {bridge(xs[0],n)} {bridge(xs[1],n)})'
 if op=='iff':return f'(stableIffBridge {bridge(xs[0],n)} {bridge(xs[1],n)} {stable(xs[0],n)} {stable(xs[1],n)})'
 raise ValueError(op)

def main():
 out=Path('modeq-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[];failed=[]
 for line in open('modeq-next/recognized.ndjson'):
  name,ast=json.loads(line);_,tys,F=ast;n=len(tys)
  if not all(t=='Int' for t in tys):continue
  vs=[(V(f'p{i}'),V(f'n{i}')) for i in range(n)];vars=list(itertools.chain.from_iterable(vs));vals={f'x{i}':pminus(vv(p),vv(q)) for i,(p,q) in enumerate(vs)}
  try:
   f=formula(F,vs);pr=solve(F,vs,vals,n)
   if pr is None:failed.append([name,'outside polynomial witness solver']);continue
   g=lower(alls(vars,f));p=lower(gens(vars,pr))
   id='modeq_auto_'+hashlib.sha256(json.dumps(g,separators=(',',':')).encode()).hexdigest()[:16]
   alias='modeq_auto_'+re.sub('[^A-Za-z0-9]+','_',name).lower()+('_prime' if name.endswith("'") else '')
   args=' '.join(f'(encode x{i}).pos (encode x{i}).neg' for i in range(n))
   params=' '.join(f'(x{i}:Int)' for i in range(n))
   host=f'theorem {alias} {params} : {lp(F,n)} := by\n  exact {bridge(F,n)}.mp (Replay_{id}.exportedNegative {args})'
   (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
   rows.append(dict(source=name,id=id,alias=alias,theorem=host,ast=ast))
  except (ValueError,KeyError,IndexError,AttributeError,TypeError) as e:failed.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
 (out/'failed.json').write_text(json.dumps(failed,indent=2)+'\n')
 print(len(rows),'proposed',len({r['id'] for r in rows}),'unique pins',len(failed),'unsupported')
 print([r['source'] for r in rows])
if __name__=='__main__':main()
