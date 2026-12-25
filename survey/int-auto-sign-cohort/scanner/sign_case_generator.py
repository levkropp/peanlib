#!/usr/bin/env python3
"""Automatic finite sign/magnitude partitions for universal signed algebra.
No source theorem proofs read. PA proof templates are untrusted; successful
kernel and standalone checks, exact imported type comparison, and independent
fresh import are required before reporting coverage.
"""
import json,glob,re,sys,itertools,collections,hashlib
from pathlib import Path
sys.path.insert(0,'peanlib-public/survey/signed-rational')
from signed_tasks import V,add,mul,eq,le,imp,neg,conj,alls,gens,gen,obtain,intro,mp,have,trans,symm,rw,congr,use,witness,both,dne,absurd,lower
def s(x):return ['s',x]
def lt(x,y):return ['lt',x,y]
def poly(t):
 if isinstance(t,V):return {tuple([str(t)]):1}
 if isinstance(t,int):return {():t} if t else {}
 if t[0]=='s':return padd(poly(t[1]),{():1})
 a,b=poly(t[1]),poly(t[2])
 if t[0]=='+':return padd(a,b)
 if t[0]=='*':
  z=collections.Counter()
  for i,c in a.items():
   for j,d in b.items():z[tuple(sorted(i+j))]+=c*d
  return dict(z)
 raise ValueError(t)
def padd(a,b,k=1):
 z=collections.Counter(a)
 for i,c in b.items():z[i]+=k*c
 return {i:c for i,c in z.items() if c}
def gap(a,b,strict=False):return padd(padd(poly(b),poly(a),-1),{():1},-int(strict))
def toterm(p):
 assert all(c>=0 for c in p.values()),p
 parts=[]
 for mon,c in sorted(p.items()):
  if not c:continue
  if c>255:return None
  t=None
  for v in mon:t=V(v) if t is None else mul(t,V(v))
  parts.append(c if t is None else t if c==1 else mul(c,t))
 q=0
 for part in parts:q=part if q==0 else add(q,part)
 return q
def orderproof(a,b,strict):
 W=toterm(gap(a,b,strict)) if all(c>=0 for c in gap(a,b,strict).values()) else None
 return witness(W,'ring') if W is not None else None
def lt_to_le(a,b,d):
 return mp(lt(a,b),mp(le(a,s(a)),use('le_trans',a,s(a),b),use('le_succ',a)),d)
def ordercontr(a,b,strict,opposite):
 # Opposite means for ≤, strict b<a; for <, weak b≤a.
 A=lt(a,b) if strict else le(a,b)
 B=le(b,a) if strict else lt(b,a)
 if strict:
  AB=lt_to_le(a,b,'hyp')
  Eq=eq(a,b)
  pr=mp(B,mp(le(a,b),use('le_antisymm',a,b),AB),opposite)
  contra=mp(Eq,mp(A,use('lt_ne',a,b),'hyp'),pr)
 else:
  BA=lt_to_le(b,a,opposite)
  Eq=eq(b,a)
  pr=mp(A,mp(le(b,a),use('le_antisymm',b,a),BA),'hyp')
  contra=mp(Eq,mp(B,use('lt_ne',b,a),opposite),pr)
 return intro(contra)
def solve(F):
 """Return (truth, PA proof of F or not F), or None.
    Uniform validity for all magnitude parameters is required."""
 if F=='bot':return False,intro('hyp')
 op=F[0]
 if op in ('=','lt','le'):
  a,b=F[1:]
  if op=='=':
   if not gap(a,b):return True,'ring'
   p=orderproof(a,b,True)
   if p:return False,mp(lt(a,b),use('lt_ne',a,b),p)
   p=orderproof(b,a,True)
   if p:return False,intro(mp(eq(b,a),mp(lt(b,a),use('lt_ne',b,a),p),symm('hyp')))
   return None
  p=orderproof(a,b,op=='lt')
  if p:return True,p
  p=orderproof(b,a,op=='le')
  if p:return False,ordercontr(a,b,op=='lt',p)
  return None
 if op=='not':
  return solve(imp(F[1],'bot'))
 if op=='iff':
  a,b=F[1:]
  return solve(conj(imp(a,b),imp(b,a)))
 if op=='imp':
  a,b=F[1:];A=solve(a);B=solve(b)
  if a==b:return True,intro('hyp')
  if B and B[0]:return True,intro(B[1])
  if A and not A[0]:return True,intro(absurd(mp(a,A[1],'hyp')))
  if A and A[0] and B and not B[0]:return False,intro(mp(b,B[1],mp(a,'hyp',A[1])))
  return None
 if op=='and':
  a,b=F[1:];A=solve(a);B=solve(b)
  if A and B and A[0] and B[0]:return True,both(A[1],B[1])
  if A and not A[0]:return False,intro(mp(a,A[1],['left',b,'hyp']))
  if B and not B[0]:return False,intro(mp(b,B[1],['right',a,'hyp']))
  return None
 raise ValueError(F)

def code(E,vs,cats):
 op,ty,*xs=E
 if ty!='Int':raise ValueError('only all-Int partition')
 if op=='var':
  i=len(vs)-1-xs[0];cat=cats[i];z=vs[i]
  if cat==0:return 0,0
  if cat==1:return 1,0
  if cat==2:return 0,1
  if cat==3:return s(s(z)),0
  if cat==4:return 0,s(s(z))
  raise ValueError(cat)
 if op=='const':return xs[0],0
 op,*xs=xs
 a,b=code(xs[0],vs,cats)
 if op=='neg':return b,a
 c,d=code(xs[1],vs,cats)
 if op=='add':return add(a,c),add(b,d)
 if op=='sub':return add(a,d),add(b,c)
 if op=='mul':return add(mul(a,c),mul(b,d)),add(mul(b,c),mul(a,d))
 raise ValueError(op)
def arithmetic(F,vs,cats):
 op,*xs=F
 if op in ('eq','le','lt'):
  ty,E,G=xs
  if ty!='Int':raise ValueError(ty)
  p,n=code(E,vs,cats);q,m=code(G,vs,cats)
  return [{'eq':'=','le':'le','lt':'lt'}[op],add(p,m),add(n,q)]
 if op=='false':return 'bot'
 if op=='true':return imp('bot','bot')
 if op=='not':return neg(arithmetic(xs[0],vs,cats))
 if op=='or':return imp(neg(arithmetic(xs[0],vs,cats)),arithmetic(xs[1],vs,cats))
 if op in ('imp','and','iff'):return [op,*[arithmetic(t,vs,cats) for t in xs]]
 raise ValueError(op)

def leanTerm(E,n):
 op,ty,*xs=E
 if op=='var':return 'x'+str(n-1-xs[0])
 if op=='const':return f'({xs[0]} : Int)'
 op,*xs=xs
 if op=='neg':return f'(-{leanTerm(xs[0],n)})'
 return f'({leanTerm(xs[0],n)} '+{'add':'+','sub':'-','mul':'*'}[op]+f' {leanTerm(xs[1],n)})'
def leanProp(F,n):
 op,*xs=F
 if op in ('eq','le','lt'):return '('+leanTerm(xs[1],n)+{'eq':' = ','le':' ≤ ','lt':' < '}[op]+leanTerm(xs[2],n)+')'
 if op=='true':return 'True'
 if op=='false':return 'False'
 if op=='not':return f'(¬ {leanProp(xs[0],n)})'
 return '('+leanProp(xs[0],n)+{'imp':' → ','and':' ∧ ','or':' ∨ ','iff':' ↔ '}[op]+leanProp(xs[1],n)+')'

def mag(j,cat):
 if cat==0:return ('0',False)
 if cat==1:return ('1',False)
 if cat==2:return ('1',True)
 if cat==3:return (f'Nat.succ (Nat.succ k{j})',False)
 if cat==4:return (f'Nat.succ (Nat.succ k{j})',True)
 raise ValueError(cat)
def lcode(E,cats):
 op,ty,*xs=E
 if op=='var':
  j=len(cats)-1-xs[0];m,negative=mag(j,cats[j])
  return f'(rawNeg (natCode ({m})))' if negative else f'(natCode ({m}))'
 if op=='const':return f'(natCode {xs[0]})'
 op,*xs=xs
 a=lcode(xs[0],cats)
 if op=='neg':return f'(rawNeg {a})'
 b=lcode(xs[1],cats)
 if op=='sub':return f'(rawAdd {a} (rawNeg {b}))'
 return '('+{'add':'rawAdd','mul':'rawMul'}[op]+f' {a} {b})'
def lsem(E,cats):
 op,ty,*xs=E
 if op=='var':
  j=len(cats)-1-xs[0];m,negative=mag(j,cats[j])
  return f'(neg_correct (natCode ({m})) (natCode_correct ({m})))' if negative else f'(natCode_correct ({m}))'
 if op=='const':return f'(natCode_correct {xs[0]})'
 op,*xs=xs;a=lcode(xs[0],cats);h=lsem(xs[0],cats)
 if op=='neg':return f'(neg_correct {a} {h})'
 b=lcode(xs[1],cats);k=lsem(xs[1],cats)
 if op=='sub':return f'(add_correct {a} (rawNeg {b}) {h} (neg_correct {b} {k}))'
 return '('+{'add':'add_correct','mul':'mul_correct'}[op]+f' {a} {b} {h} {k})'
def fbridge(F,cats):
 op,*xs=F
 if op in ('eq','le','lt'):
  _,E,G=xs
  fn={"eq":"eqBridge","le":"leBridge","lt":"ltBridge"}[op]
  return f"({fn} {lcode(E,cats)} {lcode(G,cats)} {lsem(E,cats)} {lsem(G,cats)})"
 if op=='true':return 'trueBridge'
 if op=='false':return '(Iff.rfl : False↔False)'
 if op=='not':return f'(not_congr {fbridge(xs[0],cats)})'
 return '('+{'imp':'impBridge','and':'andBridge','or':'orBridge','iff':'iffBridge'}[op]+' '+fbridge(xs[0],cats)+' '+fbridge(xs[1],cats)+')'
def selection(i,remaining,h,no,bridge,depth=0):
 if remaining==1:return f'{no} ({bridge}.mp {h})'
 if i==0:return f'{h} (fun p{depth} _ => {no} ({bridge}.mp p{depth}))'
 return f'{h} (fun _ tail{depth} => {selection(i-1,remaining-1,"tail"+str(depth),no,bridge,depth+1)})'
def branch(F,cats,id):
 n=len(cats);ordr=0
 for k in cats:ordr=ordr*5+k
 args=' '.join('k'+str(i) if c in (3,4) else '0' for i,c in enumerate(cats))
 H=f'  have H := Replay_{id}.exportedNegative {args}'
 return [H,'  apply Decidable.byContradiction','  intro no','  exact '+selection(ordr,5**n,'H','no',fbridge(F,cats))]
def proof_cases(F,n,id,j=0,cats=()):
 if j==n:return branch(F,cats,id)
 # ofNat zero,+1,+>=2 and negSucc -1,->=2. Only branch variables kJ denote residual magnitude.
 # Indent every step from a fixed indentation base.
 def nest(lines,k):return [' '*k+x for x in lines]
 return [f'  cases x{j} with',
         f'  | ofNat m{j} =>',f'    cases m{j} with',
         f'    | zero =>',*nest(proof_cases(F,n,id,j+1,cats+(0,)),4),
         f'    | succ u{j} =>',f'      cases u{j} with',
         f'      | zero =>',*nest(proof_cases(F,n,id,j+1,cats+(1,)),6),
         f'      | succ k{j} =>',*nest(proof_cases(F,n,id,j+1,cats+(3,)),6),
         f'  | negSucc m{j} =>',f'    cases m{j} with',
         f'    | zero =>',*nest(proof_cases(F,n,id,j+1,cats+(2,)),4),
         f'    | succ k{j} =>',*nest(proof_cases(F,n,id,j+1,cats+(4,)),4)]

def allcase(F,n):
 vs=[V('k'+str(j)) for j in range(n)];forms=[];proofs=[]
 for cats in itertools.product(range(5),repeat=n):
  f=arithmetic(F,vs,cats)
  rule=solve(f)
  if not rule or not rule[0]:return None,cats
  forms.append(f);proofs.append(rule[1])
 z=forms[-1];d=proofs[-1]
 for f,p in zip(reversed(forms[:-1]),reversed(proofs[:-1])):
  z=conj(f,z);d=both(p,d)
 return (lower(alls(vs,z)),lower(gens(vs,d))),None

def main():
 out=Path('signed-auto/sign-cases');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[json.loads(x) for f in glob.glob('signed-auto/batches/*.ndjson') for x in open(f)]
 old={r['source'] for d in ['int-tranche-package','int-tranche-two-package'] for r in json.load(open(d+'/scope-evidence-fragment.json'))['entries']}
 result=[];failed=[]
 for name,ast in rows:
  if name in old:continue
  _,tys,F=ast;n=len(tys)
  if not 1<=n<=2 or any(t!='Int' for t in tys):continue
  try: sol,bad=allcase(F,n)
  except ValueError as e: failed.append([name,str(e)]);continue
  if sol is None:failed.append([name,bad]);continue
  goal,proof=sol
  id='signed_auto_'+hashlib.sha256(json.dumps(goal,separators=(',',':')).encode()).hexdigest()[:16]
  (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',goal,'?'],separators=(',',':'))+'\n')
  (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',goal,proof],separators=(',',':'))+'\n')
  alias='signed_auto_'+re.sub('[^a-zA-Z0-9]+','_',name).lower()
  if name.endswith("'"):alias+='_prime'
  binders=' '.join(f'(x{i}:Int)' for i in range(n))
  host=f'theorem {alias} {binders} : {leanProp(F,n)} := by\\n' # literal corrected below
  host=host.replace('\\\\n','\\n')
  host='\n'.join([f'theorem {alias} {binders} : {leanProp(F,n)} := by',*proof_cases(F,n,id)])
  result.append(dict(source=name,id=id,alias=alias,theorem=host,ast=ast))
 (out/'proposals.json').write_text(json.dumps(result,indent=2)+'\n')
 (out/'failed.json').write_text(json.dumps(failed,indent=2)+'\n')
 print(len(result),'automatically proved proposed source names,',len({r['id'] for r in result}),'distinct PA pins,',len(failed),'non-solvable uniform partitions')
 print('names:',', '.join(r['source'] for r in result))
if __name__=='__main__':main()

