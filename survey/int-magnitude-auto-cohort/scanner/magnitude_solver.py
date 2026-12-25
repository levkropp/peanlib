#!/usr/bin/env python3
"""Finite sign/magnitude partition PA proofs with explicit arithmetic
normalization facts, checked independently of Lean interpretation."""
import json,sys,pathlib,itertools,hashlib,re
sys.path[:0]=['peanlib-public/survey/int-auto-sign-cohort/scanner','peanlib-public/survey/signed-rational','modeq-next']
from signed_tasks import *
import sign_case_generator as S
import mod_solver as M

def suc(x):return ['s',x]
def lt(a,b):return ['lt',a,b]
def render(t):
 if isinstance(t,V):return str(t)
 if isinstance(t,int):return f'({t}:Nat)'
 op,*xs=t
 if op=='s':return f'(Nat.succ {render(xs[0])})'
 return f'({render(xs[0])} {op} {render(xs[1])})'
def rc(a):
 return f'(Code.mk {render(a[0])} {render(a[1])})'
def rawadd(a,b):return add(a[0],b[0]),add(a[1],b[1])
def rawneg(a):return a[::-1]
def rawmul(a,b):return add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))
def eqv(a,b):return eq(add(a[0],b[1]),add(a[1],b[0]))
def normalize(P,N):
 D=M.pminus(S.poly(P),S.poly(N))
 if all(x>=0 for x in D.values()):return 1 if D else 0,S.toterm(D),D
 if all(x<=0 for x in D.values()):
  D=M.pminus({},D);return -1,S.toterm(D),D
 raise ValueError('non-uniform sign of composite expression')
def mag_value(cat,j):
 z=V('k'+str(j))
 if cat==0:return 0,False
 if cat==1:return 1,False
 if cat==2:return 1,True
 if cat==3:return suc(suc(z)),False
 if cat==4:return suc(suc(z)),True
 raise ValueError(cat)

def prop(E,n,cats=None,tys=None):
 op,ty,*xs=E
 if op=='var':
  j=n-1-xs[0]
  if cats is None:return f'x{j}'
  m,neg=mag_value(cats[j],j)
  if ty=='Nat':return render(m)
  return f'(-({render(m)}:Int))' if neg else f'({render(m)}:Int)'
 if op=='const':return f'({xs[0]}:{ty})'
 op,*xs=xs;x=prop(xs[0],n,cats,tys)
 if op=='neg':return f'(-{x})'
 if op=='natCast':return f'(Int.ofNat {x})'
 if op=='succ':return f'(Nat.succ {x})'
 if op in ('natAbs','toNat','sign','abs'):
  fun={"natAbs":"Int.natAbs","toNat":"Int.toNat","sign":"Int.sign","abs":"iabs"}[op]
  return f"({fun} {x})"
 if op=='powFixed':return f'({x}^{xs[1]})'
 y=prop(xs[1],n,cats,tys)
 return f'({x} '+{'add':'+','mul':'*','sub':'-','tsub':'-'}[op]+f' {y})'
def pformula(F,n,cats=None,tys=None):
 op,*xs=F
 if op in ('eq','le','lt'):
  return '('+prop(xs[1],n,cats,tys)+{'eq':' = ','le':' ≤ ','lt':' < '}[op]+prop(xs[2],n,cats,tys)+')'
 if op=='false':return 'False'
 if op=='true':return 'True'
 if op=='not':return f'(¬ {pformula(xs[0],n,cats,tys)})'
 return '('+pformula(xs[0],n,cats,tys)+{'imp':' → ','and':' ∧ ','or':' ∨ ','iff':' ↔ '}[op]+pformula(xs[1],n,cats,tys)+')'
def stable(F,n,cats,tys):return f'(fun h : ¬¬{pformula(F,n,cats,tys)} => Decidable.byContradiction h)'

class Builder:
 def __init__(self,tys,cats):
  self.tys=tys;self.cats=cats;self.n=len(tys);self.facts=[]
 def fact(self,F):
  # Each saved expression is the exact PA arithmetic leaf used by host.
  i=len(self.facts);self.facts.append(F);return 'N'+str(i)
 def value(self,E):
  op,ty,*xs=E;n=self.n;cats=self.cats
  if op=='var':
   j=n-1-xs[0];m,negative=mag_value(cats[j],j)
   if ty=='Nat':return m,'rfl'
   if negative:return (0,m),f'(neg_correct _ (natCode_correct {render(m)}))'
   return (m,0),f'(natCode_correct {render(m)})'
  if op=='const':
   if ty=='Nat':return xs[0],'rfl'
   return (xs[0],0),f'(natCode_correct {xs[0]})'
  op,*xs=xs;v,h=self.value(xs[0])
  if ty=='Int' and op in ('add','sub','mul','neg','natCast'):
   if op=='natCast':return (v,0),f'(natCastVal {prop(xs[0],n,cats)} {h})'
   if op=='neg':return rawneg(v),f'(neg_correct {rc(v)} {h})'
   w,k=self.value(xs[1])
   if op=='sub':return rawadd(v,rawneg(w)),f'(add_correct {rc(v)} (rawNeg {rc(w)}) {h} (neg_correct {rc(w)} {k}))'
   f='add_correct' if op=='add' else 'mul_correct'
   return (rawadd if op=='add' else rawmul)(v,w),f'({f} {rc(v)} {rc(w)} {h} {k})'
  if ty=='Nat' and op in ('add','mul','succ','tsub'):
   if op=='succ':return suc(v),f'(natSuccVal {h})'
   w,k=self.value(xs[1])
   if op=='tsub':
    sign,t,D=normalize(v,w)
    if sign>=0:
     fact=self.fact(eq(add(w,t),v))
     return t,f'(tsubPos {prop(xs[0],n,cats)} {prop(xs[1],n,cats)} {h} {k} {fact})'
    fact=self.fact(eq(add(v,t),w))
    return 0,f'(tsubNeg {prop(xs[0],n,cats)} {prop(xs[1],n,cats)} {h} {k} {fact})'
   f='natAddVal' if op=='add' else 'natMulVal'
   return (add if op=='add' else mul)(v,w),f'({f} {h} {k})'
  if op in ('natAbs','abs','toNat','sign'):
   sign,t,D=normalize(*v)
   if op=='sign' and sign!=0:
    if D.get((),0)<1:raise ValueError('sign may be zero')
    k=S.toterm(M.pminus(D,M.cn(1)));t=suc(k)
   target=(t,0) if sign>=0 else (0,t)
   eqn=eqv(v,target);fact=self.fact(eqn)
   suffix='Pos' if sign>=0 else 'Neg'
   if op=='natAbs':return t,f'(magnitude{suffix} {rc(v)} {render(t)} {h} {fact})'
   if op=='abs':return (t,0),f'(abs{suffix} {rc(v)} {render(t)} {h} {fact})'
   if op=='toNat':return t if sign>=0 else 0,f'(toNat{suffix} {rc(v)} {render(t)} {h} {fact})'
   if sign==0:return (0,0),f'(signZero {rc(v)} {h} {fact})'
   return ((1,0) if sign>0 else (0,1)),f'(sign{suffix} {rc(v)} {render(k)} {h} {fact})'
  raise ValueError('unsupported operation '+op)
 def form(self,F):
  op,*xs=F
  if op in ('eq','le','lt'):
   ty,a,b=xs;v,h=self.value(a);w,k=self.value(b)
   cop={'eq':'=','le':'le','lt':'lt'}[op]
   if ty=='Nat':
    f={'eq':'natEqVal','le':'natLeVal','lt':'natLtVal'}[op]
    return [cop,v,w],f'({f} {prop(a,self.n,self.cats)} {prop(b,self.n,self.cats)} {h} {k})'
   f={'eq':'eqBridge','le':'signedLeBridge','lt':'ltBridge'}[op]
   return [cop,add(v[0],w[1]),add(v[1],w[0])],f'({f} {rc(v)} {rc(w)} {h} {k})'
  if op=='false':return 'bot','(Iff.rfl : False↔False)'
  if op=='true':return imp('bot','bot'),'trueBridge'
  if op=='not':
   A,p=self.form(xs[0]);return neg(A),f'(not_congr {p})'
  if op in ('imp','and','iff','or'):
   A,p=self.form(xs[0]);B,q=self.form(xs[1])
   if op=='iff':
    return ['iff',A,B],f'(stableIffBridge {p} {q} {stable(xs[0],self.n,self.cats,self.tys)} {stable(xs[1],self.n,self.cats,self.tys)})'
   if op=='or':return imp(neg(A),B),f'(disjBridge {p} {q})'
   if op=='and':return conj(A,B),f'(conjBridge {p} {q})'
   return imp(A,B),f'(congrImp {p} {q})'
  raise ValueError(op)

def arithdiff(F):return M.pminus(S.poly(F[1]),S.poly(F[2]))
def transfer_eq(A,B):
 _,a,b=A;_,c,d=B
 # same polynomial difference; balance with explicit premise equality.
 vals={x:M.vv(x) for x in set(y for m in [*arithdiff(A),*arithdiff(B)] for y in m)}
 return intro(M.eqproof(B,[A],[M.cn(1)],vals))
def transfer_order(A,B):
 k=V('kgap');op,a,b=A;_,c,d=B
 left=lambda v:suc(v) if op=='lt' else v
 H=eq(add(left(a),k),b);T=eq(add(left(c),k),d)
 return intro(obtain(k,H,'hyp',witness(k,trans(H[1],'ring',trans(H[2],'hyp','ring'))))) if a==c and b==d else intro(obtain(k,H,'hyp',witness(k,M.eqproof(T,[H],[M.cn(1)],{}))))
def solve(F):
 s=S.solve(F)
 if s:return s
 if F[0] in ('iff','imp'):
  A,B=F[1:]
  if isinstance(A,list) and isinstance(B,list) and A[0]==B[0] and A[0] in ('=','le','lt') and arithdiff(A)==arithdiff(B):
   transfn=transfer_eq if A[0]=='=' else transfer_order
   if F[0]=='imp':return True,transfn(A,B)
   return True,both(transfn(A,B),transfn(B,A))
  if F[0]=='iff':
   a=solve(imp(A,B));b=solve(imp(B,A))
   if a and a[0] and b and b[0]:return True,both(a[1],b[1])
 return None

def branch_build(F,tys,cats):
 b=Builder(tys,cats)
 # For an implication whose antecedent is uniformly false, no need to
 # interpret a potentially sign-ambiguous consequent.
 if F[0]=='imp':
  A,abr=b.form(F[1]);x=solve(A)
  if x and not x[0]:
   return b.facts,neg(A),x[1],f'(not_congr {abr})','absurd_antecedent'
 G,gbr=b.form(F);r=solve(G)
 if not r or not r[0]:raise ValueError('polynomial solver failed')
 return b.facts,G,r[1],gbr,'full'
def selection(i,remaining,h,no,bridge,depth=0):
 if remaining==1:return f'{no} ({bridge}.mp {h})' if bridge else f'{no} {h}'
 if i==0:return f'{h} (fun p{depth} _ => {no} ({bridge}.mp p{depth}))' if bridge else f'{h} (fun p{depth} _ => {no} p{depth})'
 return f'{h} (fun _ tail{depth} => {selection(i-1,remaining-1,"tail"+str(depth),no,bridge,depth+1)})'
def leaf_prop(F):
 op,*xs=F
 assert op=='='
 return render(xs[0])+' = '+render(xs[1])
def branch_code(data,total,id,F,tys):
 cats,facts,g,pr,gbr,kind,offset=data
 args=' '.join('k'+str(i) if c in (3,4) else '0' for i,c in enumerate(cats))
 lines=[f'  have H := Replay_{id}.exportedNegative {args}']
 for i,f in enumerate(facts):
  lines.extend([f'  have N{i} : {leaf_prop(f)} := by','    apply Decidable.byContradiction','    intro no',f'    exact {selection(offset+i,total,"H","no",None)}'])
 if kind=='absurd_antecedent':
  p=pformula(F[1],len(tys),cats,tys)
  lines+=[f'  have noAnte : ¬ {p} := by','    apply Decidable.byContradiction','    intro no',f'    exact {selection(offset+len(facts),total,"H","no",gbr)}','  exact fun h => False.elim (noAnte h)']
 else:
  lines+=['  apply Decidable.byContradiction','  intro no','  exact '+selection(offset+len(facts),total,'H','no',gbr)]
 return lines

def cases_code(F,tys,id,branches,total,j=0,cats=()):
 if j==len(tys):return branch_code(branches[cats],total,id,F,tys)
 def rec(cat):return cases_code(F,tys,id,branches,total,j+1,cats+(cat,))
 def nest(xs,k):return [' '*k+x for x in xs]
 if tys[j]=='Nat':
  return [f'  cases x{j} with','  | zero =>',*nest(rec(0),4),f'  | succ m{j} =>',f'    cases m{j} with','    | zero =>',*nest(rec(1),6),f'    | succ k{j} =>',*nest(rec(3),6)]
 return [f'  cases x{j} with',f'  | ofNat m{j} =>',f'    cases m{j} with','    | zero =>',*nest(rec(0),6),f'    | succ u{j} =>',f'      cases u{j} with','      | zero =>',*nest(rec(1),8),f'      | succ k{j} =>',*nest(rec(3),8),f'  | negSucc m{j} =>',f'    cases m{j} with','    | zero =>',*nest(rec(2),6),f'    | succ k{j} =>',*nest(rec(4),6)]
def make(name,ast):
 _,tys,F=ast;n=len(tys)
 if not 1<=n<=3:raise ValueError('large family')
 modes=[(0,1,3) if t=='Nat' else (0,1,2,3,4) for t in tys]
 if __import__('math').prod(len(x) for x in modes)>30:raise ValueError('too many partitions')
 leaves=[];proofs=[];branches={}
 for cats in itertools.product(*modes):
  try:facts,f,pr,gbr,kind=branch_build(F,tys,cats)
  except ValueError as e:raise ValueError(f'{cats}: {e}')
  branches[cats]=(cats,facts,f,pr,gbr,kind,len(leaves))
  leaves.extend([*facts,f]);proofs.extend([*['ring']*len(facts),pr])
 G=leaves[-1];D=proofs[-1]
 for A,p in zip(reversed(leaves[:-1]),reversed(proofs[:-1])):G=conj(A,G);D=both(p,D)
 vars=[V('k'+str(j)) for j in range(n)]
 task=lower(alls(vars,G));proof=lower(gens(vars,D))
 id='magnitude_auto_'+hashlib.sha256(json.dumps(task,separators=(',',':')).encode()).hexdigest()[:16]
 alias='magnitude_auto_'+re.sub('[^A-Za-z0-9]+','_',name).lower()+('_prime' if name.endswith("'") else '')
 params=' '.join(f'(x{i}:{t})' for i,t in enumerate(tys));ty=f'∀ {params}, {pformula(F,n)}'
 theorem='\n'.join([f'theorem {alias} : {ty} := by', '  intro '+' '.join(f'x{i}' for i in range(n)),*cases_code(F,tys,id,branches,len(leaves))])
 normalized='"abs"' in json.dumps(ast)
 return dict(source=name,id=id,alias=alias,theorem=theorem,normalizedType=ty if normalized else None,ast=ast,branches=len(branches),leaves=len(leaves)),task,proof

def main():
 P=pathlib.Path.cwd();out=P/'abs-next/auto';out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 done={r['source'] for r in json.load(open(P/'peanlib-public/sources/scope-evidence.json'))['entries']}
 for f in P.glob('*/package/scope-evidence-fragment.json'):done|={r['source'] for r in json.load(open(f))['entries']}
 for f in P.glob('*/final-package/scope-evidence-fragment.json'):done|={r['source'] for r in json.load(open(f))['entries']}
 rows=[];failed=[]
 for line in open('abs-next/recognized.ndjson'):
  name,ast=json.loads(line)
  if name in done:continue
  try:
   r,g,p=make(name,ast);i=r['id']
   (out/'tasks'/(i+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(i+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
   rows.append(r)
  except (ValueError,KeyError,TypeError,IndexError,AttributeError) as e:failed.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n');(out/'failed.json').write_text(json.dumps(failed,indent=2)+'\n')
 print(len(rows),'proposed',len({r['id'] for r in rows}),'pins',len(failed),'unsupported')
 print([(r['source'],r['branches'],r['leaves']) for r in rows]);print(failed)
if __name__=='__main__':main()
