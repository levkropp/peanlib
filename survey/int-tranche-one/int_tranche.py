#!/usr/bin/env python3
"""Generate individual pinned PA tasks for the exact signed Int elementary tranche."""
from pathlib import Path
import json,re

# Variables and signed expression notation.
def N(x):return ('nat',x)
def Z(x):return ('int',x)
def C(x):return ('const',x)
def A(x,y):return ('add',x,y)
def M(x,y):return ('mul',x,y)
def G(x):return ('neg',x)
def S(x,y):return A(x,G(y))
def inc(x):return A(x,C(1))
def dec(x):return S(x,C(1))
def ns(x):return ('natsucc',x)
def bit0(x):return M(C(2),x)
def bit1(x):return A(M(C(2),x),C(1))
def eq(x,y):return ['=',x,y]
def lt(x,y):return ['lt',x,y]
def mul(x,y):return ['*',x,y]
def add(x,y):return ['+',x,y]
def wrap(op,body,k):
 for _ in range(k):body=[op,body]
 return body
def pa_nat(t,env):
 if type(t)==str:return ['v',env.index(t)]
 if type(t)==int:return t
 if t[0]=='s':return ['s',pa_nat(t[1],env)]
 raise ValueError(t)
def coords(E,env):
 op,*xs=E
 if op=='nat':return pa_nat(xs[0],env),0
 if op=='natsucc':return ['s',pa_nat(xs[0],env)],0
 if op=='int':return ['v',env.index(xs[0]+'P')],['v',env.index(xs[0]+'N')]
 if op=='const':return (xs[0],0) if xs[0]>=0 else (0,-xs[0])
 p,n=coords(xs[0],env)
 if op=='neg':return n,p
 q,m=coords(xs[1],env)
 if op=='add':return add(p,q),add(n,m)
 if op=='mul':return add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))
 raise ValueError(E)
def atom(E,F,env,op='='):
 p,n=coords(E,env);q,m=coords(F,env)
 return [op,add(p,m),add(n,q)]
def lex_nat(t):
 if type(t) in (str,int):return str(t)
 if t[0]=='s':return f'Nat.succ ({lex_nat(t[1])})'
 raise ValueError(t)
def lc(E):
 op,*xs=E
 if op=='int':return f'(encode {xs[0]})'
 if op=='nat':return f'(natCode ({lex_nat(xs[0])}))'
 if op=='natsucc':return f'(natCode (Nat.succ {lex_nat(xs[0])}))'
 if op=='const':return f'(natCode {xs[0]})' if xs[0]>=0 else f'(rawNeg (natCode {-xs[0]}))'
 if op=='neg':return f'(rawNeg {lc(xs[0])})'
 return '('+{'add':'rawAdd','mul':'rawMul'}[op]+' '+lc(xs[0])+' '+lc(xs[1])+')'
def le(E):
 op,*xs=E
 if op=='int':return xs[0]
 if op=='nat':return f'(({lex_nat(xs[0])}) : Int)'
 if op=='natsucc':return f'((Nat.succ {lex_nat(xs[0])}) : Int)'
 if op=='const':return f'({xs[0]} : Int)'
 if op=='neg':return f'(-{le(xs[0])})'
 return '('+le(xs[0])+{'add':' + ','mul':' * '}[op]+le(xs[1])+')'
def sem(E):
 op,*xs=E
 if op=='int':return f'(decode_encode {xs[0]})'
 if op=='nat':return f'(natCode_correct ({lex_nat(xs[0])}))'
 if op=='natsucc':return f'(natCode_correct (Nat.succ {lex_nat(xs[0])}))'
 if op=='const':
  if xs[0]>=0:return f'(natCode_correct {xs[0]})'
  return f'(neg_correct (natCode {-xs[0]}) (natCode_correct {-xs[0]}))'
 if op=='neg':return f'(neg_correct {lc(xs[0])} {sem(xs[0])})'
 return f"({'add_correct' if op=='add' else 'mul_correct'} {lc(xs[0])} {lc(xs[1])} {sem(xs[0])} {sem(xs[1])})"
def bridge(E,F,op='='):
 return f"({'eqBridge' if op=='=' else 'ltBridge'} {lc(E)} {lc(F)} {sem(E)} {sem(F)})"
def ident(name):return 'int_tranche_'+re.sub('[^a-zA-Z0-9]+','_',name).lower()
def vars(*items):
 return [(x,'Int' if t=='z' else 'Nat') for x,t in items]

a,b,c=map(Z,['a','b','c']);n,m=map(N,['n','m'])
z1=vars(('a','z'));z2=vars(('a','z'),('b','z'));n1=vars(('n','n'));n2=vars(('n','n'),('m','n'))
rows=[]
def row(source,xs,E,F,op='=',premise=None,witness=None,target=None,proof=None):
 id=ident(source)
 env=[]
 for x,t in xs:env.extend([x+'P',x+'N'] if t=='Int' else [x])
 env.reverse()
 formula=atom(E,F,env,op)
 if premise:
  L,R=premise; P=atom(L,R,env)
  formula=['imp',P,formula]
 if proof:
  D=proof(E,F,env)
 elif op=='lt':
  D=['witness',pa_nat(witness,env),'ring']
 elif premise:
  D=['intro','auto']
 else:D='ring'
 body=wrap('gen',D,len(env));goal=wrap('all',formula,len(env))
 args=' '.join(y for x,t in xs for y in ([f'(encode {x}).pos',f'(encode {x}).neg'] if t=='Int' else [x]))
 binders=' '.join(f'({x} : {t})' for x,t in xs)
 prop=le(E)+(' = ' if op=='=' else ' < ')+le(F)
 if premise:prop=le(premise[0])+' = '+le(premise[1])+' → '+prop
 # Type source binder syntax can be exactly overridden (definitional equality tested).
 target=target or f'{binders} : {prop}'
 lines=[f'theorem {id} {target} := by']
 if premise:lines.append('  intro h')
 replay=f'Replay_{id}.exportedNegative {args}'
 if premise:replay+=' ('+bridge(*premise)+'.mpr h)'
 lines.append(f'  exact {bridge(E,F,op)}.mp ({replay})')
 rows.append(dict(source=source,id=id,task=['pa',goal,'?'],draft=['pa',goal,body],
  theorem='\n'.join(lines),parameters=[x for x,_ in xs],sourceTarget=target))
def neg_inj_pf(E,F,env):
 p,n=coords(E,env);q,m=coords(F,env)
 return ['intro',['symm','hyp']]
row('Int.neg_eq_neg',z2,a,b,premise=(G(a),G(b)),proof=neg_inj_pf)
row('Int.pred_succ',z1,dec(inc(a)),a)
row('Int.succ_pred',z1,inc(dec(a)),a)
row('Int.neg_succ',z1,G(inc(a)),dec(G(a)))
row('Int.succ_neg_succ',z1,inc(G(inc(a))),G(a))
row('Int.neg_pred',z1,G(dec(a)),inc(G(a)))
row('Int.pred_neg_pred',z1,dec(G(dec(a))),G(a))
row('Int.pred_nat_succ',n1,dec(ns('n')),n)
row('Int.neg_nat_succ',n1,G(ns('n')),dec(G(n)))
row('Int.succ_neg_natCast_succ',n1,inc(G(ns('n'))),G(n))
row('Int.lt_succ_self',z1,a,inc(a),op='lt',witness=0)
row('Int.pred_self_lt',z1,dec(a),a,op='lt',witness=0)
row('Int.succ_natCast_pos',n1,C(0),inc(n),op='lt',witness='n')
row('Int.nsmul_eq_mul',vars(('n','n'),('a','z')),M(n,a),M(n,a))
row('Int.zsmul_eq_mul',vars(('a','z'),('b','z')),M(a,b),M(a,b))
row('zsmul_int_int',vars(('a','z'),('b','z')),M(a,b),M(a,b))
row('zsmul_int_one',z1,M(a,C(1)),a)
# Explicit Nat cast injectivity: the conclusion is a Nat equality.
id=ident('Int.ofNat_injective')
env=['m','n']; E=atom(n,m,env)
task=wrap('all',['imp',E,eq(['v',1],['v',0])],2)
proof=wrap('gen',['intro',['trans',add(['v',1],0),'ring',['trans',add(0,['v',0]),'hyp','ring']]],2)
rows.append(dict(source='Int.ofNat_injective',id=id,task=['pa',task,'?'],draft=['pa',task,proof],
 theorem=f'''theorem {id} : Function.Injective Int.ofNat := by
  intro n m h
  exact Replay_{id}.exportedNegative n m ((eqBridge (natCode n) (natCode m)
      (natCode_correct n) (natCode_correct m)).mpr h)'''))
# Positive Nat subtraction is exactly the predecessor graph. Share the checked
# pred_nat_succ pin under its own independent exact type bridge (including n=0 exclusion).
share_id=ident('Int.pred_nat_succ')
shared=[dict(source='Int.natCast_pred_of_pos',id=ident('Int.natCast_pred_of_pos'),shared=share_id,
 theorem=f'''theorem {ident('Int.natCast_pred_of_pos')} {{n : Nat}} (h : 0 < n) :
    ((n - 1 : Nat) : Int) = (n : Int) - 1 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n =>
    exact ({share_id} n).symm''')]
# OfNat plus negative successor: use gap k with m=n+1+k, then a polynomial theorem.
gap_source='Int.ofNat_add_negSucc_of_ge'
gap_id=ident(gap_source)
row(gap_source,vars(('n','n'),('m','n')),A(A(ns('n'),m),G(ns('n'))),m)
# The raw polynomial lemma represents n+1+m−(n+1)=m. Host source type is
# recovered by Nat.le.dest and exact natural subtraction cancellation.
rows[-1]['theorem']=rows[-1]['theorem'].replace(f'theorem {gap_id}',f'theorem {gap_id}_gap',1)+f'''
theorem {gap_id} {{m n : Nat}} (h : n.succ ≤ m) :
    Int.ofNat m + Int.negSucc n = Int.ofNat (m - n.succ) := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  have hk : m - n.succ = k := by
    rw [← e, add_sub_cancel_left_cf]
  have hs : ((n.succ : Nat) : Int) = (n.succ : Int) := rfl
  have hsum : ((n.succ + k : Nat) : Int) = (n.succ : Int) + (k : Int) := rfl
  have hneg : Int.negSucc n = -(n.succ : Int) := rfl
  rw [hk, ← e]
  change ((n.succ + k : Nat) : Int) + Int.negSucc n = (k : Int)
  rw [hsum, hneg]
  exact {gap_id}_gap n k'''
# Save only exact source names present as theorem slots.
out=Path('int-tranche');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
for r in rows:
 for key,folder in [('task','tasks'),('draft','proofs')]:
  (out/folder/(r['id']+'.json')).write_text(json.dumps(r[key],separators=(',',':'))+'\n')
(out/'ports.json').write_text(json.dumps(rows+shared,indent=2)+'\n')
print(len(rows),'new pins and',len(shared),'shared-pin exact type candidates')

