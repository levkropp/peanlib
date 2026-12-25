#!/usr/bin/env python3
"""Automatic pure arithmetic ports of binary-number source types.
The binary operation semantics/injectivity module is separate infrastructure;
its own Mathlib theorem names are excluded from source-port credit."""
import json,sys,hashlib,re
from pathlib import Path
sys.path.insert(0,'signed-auto')
from sign_case_generator import *
# Only source identities with proved binary semantics; foundational host bridges
# and not-yet-supported binary order comparisons are deliberately excluded.
exclude={'PosNum.succ_to_nat','PosNum.add_to_nat','PosNum.mul_to_nat','PosNum.to_nat_pos','PosNum.lt_to_nat','PosNum.le_to_nat','PosNum.to_nat_inj',
 'Num.succ_to_nat',"Num.succ'_to_nat",'Num.add_to_nat','Num.mul_to_nat','Num.to_nat_inj','Num.lt_to_nat','Num.le_to_nat'}

def bt(E,vs):
 op,ty,*xs=E
 if op=='var':return vs[len(vs)-1-xs[0]]
 if op=='const':return xs[0]
 op,*xs=xs;a=bt(xs[0],vs)
 if op in ('pCast','nCast','pCastNum','pos'):return a
 if op in ('succ','numSucc'):return s(a)
 if op=='bit0':return add(a,a)
 if op=='bit1':return add(add(a,a),1)
 b=bt(xs[1],vs)
 return {'add':add,'mul':mul}[op](a,b)
def bf(F,vs):
 op,*xs=F
 if op in ('eq','lt','le'):
  ty,E,G=xs
  if ty!='Nat' and op!='eq':raise ValueError('binary order semantics not yet mapped')
  return [{'eq':'=','lt':'lt','le':'le'}[op],bt(E,vs),bt(G,vs)]
 if op=='not':return neg(bf(xs[0],vs))
 if op=='or':return imp(neg(bf(xs[0],vs)),bf(xs[1],vs))
 if op in ('and','imp','iff'):return [op,*[bf(x,vs) for x in xs]]
 if op=='false':return 'bot'
 if op=='true':return imp('bot','bot')
 raise ValueError(op)
def replace(f,b,t):
 if f==b:return t
 return [replace(x,b,t) for x in f] if isinstance(f,list) else f
def binary_solve(F):
 S=solve(F)
 if S and S[0]:return S[1]
 if F[0]=='imp' and F[1][0] in ('lt','le'):
  A,G=F[1:];op,a,b=A;K=V('gap')
  t=add(s(a) if op=='lt' else a,K);GG=replace(G,b,t)
  S=solve(GG)
  if S and S[0]:return intro(obtain(K,eq(t,b),'hyp',rw(b,t,symm('hyp'),S[1])))
 return None
def lterm(E,n):
 op,ty,*xs=E
 if op=='var':return 'x'+str(n-1-xs[0])
 if op=='const':
  if ty=='PosNum':assert xs[0]==1;return 'PosNum.one'
  if ty=='Num':
   assert xs[0] in (0,1);return 'Num.zero' if xs[0]==0 else '(Num.pos PosNum.one)'
  return f'({xs[0]}:Nat)'
 op,*xs=xs;a=lterm(xs[0],n)
 if op=='pCast':return f'(pVal {a})'
 if op=='nCast':return f'(@castNum Nat Nat.instOne instAddNat ⟨0⟩ {a})'
 if op=='pCastNum':return f'(@castPosNum Num _ _ {a})'
 if op=='pos':return f'(Num.pos {a})'
 if op=='numSucc':return f"(Num.succ' {a})"
 if op in ('succ','bit0','bit1'):return f'({ty}.{op} {a})'
 b=lterm(xs[1],n)
 return f'({ty}.{op} {a} {b})'
def lproof(E,n):
 op,ty,*xs=E
 if op in ('var','const'):return 'rfl'
 op,*xs=xs;x=lterm(xs[0],n);h=lproof(xs[0],n)
 if op in ('pCast','pos'):return h
 if op=='nCast':return f'(nCastVal {x} {h})'
 if op=='pCastNum':return f"(pCastNumVal' {x} {h})"
 if op=='numSucc':return f"(nSucc'Val {x} {h})"
 if op in ('succ','bit0','bit1'):
  pre={'Nat':'nat','PosNum':'p','Num':'n'}[ty]
  if ty=='Nat':return f'(natSuccVal {h})'
  return f'({pre}{op[0].upper()+op[1:]}Val {x} {h})'
 y=lterm(xs[1],n);k=lproof(xs[1],n);tag=op.title()
 if ty=='Nat':return f'(nat{tag}Val {h} {k})'
 return f"({'p' if ty=='PosNum' else 'n'}{tag}Val {x} {y} {h} {k})"
def lprop(F,n):
 op,*xs=F
 if op in ('eq','le','lt'):return '('+lterm(xs[1],n)+{'eq':' = ','le':' ≤ ','lt':' < '}[op]+lterm(xs[2],n)+')'
 if op=='true':return 'True'
 if op=='false':return 'False'
 if op=='not':return f'(¬ {lprop(xs[0],n)})'
 return '('+lprop(xs[0],n)+{'imp':' → ','and':' ∧ ','or':' ∨ ','iff':' ↔ '}[op]+lprop(xs[1],n)+')'
def bbridge(F,n):
 op,*xs=F
 if op in ('eq','le','lt'):
  ty,x,y=xs
  if op=='eq':fn={'Nat':'eqNat','PosNum':'eqP','Num':'eqN'}[ty]
  else:fn={'le':'leNat','lt':'ltNat'}[op]
  return f'({fn} {lterm(x,n)} {lterm(y,n)} {lproof(x,n)} {lproof(y,n)})'
 if op=='false':return '(Iff.rfl : False↔False)'
 if op=='true':return 'trueBridge'
 if op=='not':return f'(not_congr {bbridge(xs[0],n)})'
 return '('+{'imp':'impBridge','and':'andBridge','or':'orBridge','iff':'iffBridge'}[op]+' '+bbridge(xs[0],n)+' '+bbridge(xs[1],n)+')'
def main():
 out=Path('binary-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[];failed=[]
 for l in open('binary-next/recognized.ndjson'):
  name,ast=json.loads(l)
  if name in exclude:continue
  _,tys,F=ast;n=len(tys)
  if not all(t in ('Nat','PosNum','Num') for t in tys):continue
  if not n:continue
  vs=[V('x'+str(i)) for i in range(n)]
  try:
   f=bf(F,vs);pf=binary_solve(f)
   if pf is None:failed.append([name,'no polynomial certificate']);continue
   goal=lower(alls(vs,f));proof=lower(gens(vs,pf))
   params=' '.join(f'(x{i}:{t})' for i,t in enumerate(tys))
   args=' '.join((f'(pVal x{i})' if t=='PosNum' else f'(nVal x{i})' if t=='Num' else f'x{i}') for i,t in enumerate(tys))
   id='binary_auto_'+hashlib.sha256(json.dumps(goal,separators=(',',':')).encode()).hexdigest()[:16]
   alias='binary_auto_'+re.sub('[^A-Za-z0-9]+','_',name).lower()
   if name.endswith("'"):alias+='_prime'
   host=f'theorem {alias} {params} : {lprop(F,n)} := by\n  exact {bbridge(F,n)}.mp (Replay_{id}.exportedNegative {args})'
   (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',goal,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',goal,proof],separators=(',',':'))+'\n')
   rows.append(dict(source=name,id=id,alias=alias,theorem=host,ast=ast))
  except (ValueError,KeyError) as e:failed.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
 (out/'failed.json').write_text(json.dumps(failed,indent=2)+'\n')
 print(len(rows),'proposed binary source ports with',len({r['id'] for r in rows}),'distinct task pins',len(failed),'unsupported')
 print([r['source'] for r in rows])
if __name__=='__main__':main()

