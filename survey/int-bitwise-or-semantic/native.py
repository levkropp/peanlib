from pathlib import Path
base=Path('.work/int-bitwise-sem141/composed')
ops={
 'Or':('or','Int.lor',[[0,1,1,1],[0,1,0,0],[0,0,1,0],[0,0,0,1]],[False,True,False,False],[0,1,1,1]),
 'And':('and','Int.land',[[0,0,0,1],[0,0,1,0],[0,1,0,0],[0,1,1,1]],[False,False,True,False],[0,0,0,1]),
 'Diff':('fun x y=>x&&!y','Int.ldiff',[[0,0,1,0],[0,0,0,1],[0,1,1,1],[0,1,0,0]],[False,False,False,True],[0,0,1,0]),
 'Xor':('xor','Int.xor',[[0,1,1,0]]*4,[False]*4,[0,1,1,0])}
def fmt(t):return ' '.join(map(str,t))
def swp(t):return [t[0],t[2],t[1],t[3]]
def opt(t):return {(0,1,1,1):'or',(0,0,0,1):'and',(0,0,1,0):'(fun x y=>x&&!y)',(0,1,1,0):'bne'}[tuple(t)]
def generic(op,i,j,t):
 a='(not x)' if i else 'x';b='(not y)' if j else 'y'
 body={'Or':f'or {a} {b}','And':f'and {a} {b}','Diff':f'and {a} (not {b})','Xor':f'xor {a} {b}'}[op]
 return '(fun x y=>'+('not ('+body+')' if t else body)+')'
def mkCase(t,sw):return 'CasePA '+fmt(t)+' '+str(sw).lower()
def pair(fs):return fs[0] if len(fs)==1 else 'nPair ('+fs[0]+') ('+pair(fs[1:])+')'
def proj(h,i):
 for _ in range(i):h='(rightPA '+h+')'
 return '(leftPA '+h+')' if i<3 else h
def pack4(fs):return '(fun no=>no '+fs[0]+' (fun no=>no '+fs[1]+' (fun no=>no '+fs[2]+' '+fs[3]+')))'
S='''import SignedBitFormal
import BitwiseInterpretation
import Mathlib.Data.Int.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBitSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.BitwiseView Peanlib.BitView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev Unique := ∀ f0 f1 f2 f3 n m z w:Nat,BWGraphPA f0 f1 f2 f3 n m z→BWGraphPA f0 f1 f2 f3 n m w→z=w
abbrev CasePA (f0 f1 f2 f3:Nat) (sw:Bool) := ∀ n m z w:Nat,
  BWGraphPA f0 f1 f2 f3 n m z →
  (if sw then BWGraphPA f0 f2 f1 f3 m n w else BWGraphPA f0 f1 f2 f3 n m w) → z=w
theorem leftPA {P Q:Prop} [Stable P] (h:nPair P Q) : P := Stable.take (fun no=>h (fun p _=>no p))
theorem rightPA {P Q:Prop} [Stable Q] (h:nPair P Q) : Q := Stable.take (fun no=>h (fun _ q=>no q))
'''
for op,(f,native,tables,swaps,tags) in ops.items():
 S+='abbrev Raw'+op+' := Int.bitwise '+('('+f+')' if op=='Diff' else f)+'='+native+'\n'
 S+='abbrev Coded'+op+' := '+pair([mkCase(t,s) for t,s in zip(tables,swaps)])+'\n'
S+='''abbrev Bundle := nPair Total (nPair Unique (nPair CodedOr (nPair CodedAnd (nPair CodedDiff CodedXor))))
theorem laws : Bundle := Peanlib.SignedBitFormal.exportedNegative
theorem total : Total := leftPA laws
theorem uniqueBit : Unique := leftPA (rightPA laws)
'''
for oi,op in enumerate(ops):
 extraction='(rightPA (rightPA laws))'
 for _ in range(oi):extraction='(rightPA '+extraction+')'
 if oi<3:extraction='leftPA '+extraction
 S+=f'theorem coded{op} : Coded{op} := {extraction}\n'
for op,(f,native,tables,swaps,tags) in ops.items():
 cases=[]
 for index,(t,sw,tag) in enumerate(zip(tables,swaps,tags)):
  i,j=divmod(index,2);fg=generic(op,i,j,tag);g=opt(swp(t) if sw else t);args='n m' if sw else 'm n';tab2=swp(t) if sw else t
  a='Int.negSucc m' if i else 'Int.ofNat m';b='Int.negSucc n' if j else 'Int.ofNat n'
  out='Int.negSucc' if tag else 'Int.ofNat'
  c=f'{op.lower()}Case{index}'
  body=f'''theorem {c} (h:Raw{op}) : {mkCase(t,sw)} := by
  intro m n z w hz hw
  have ez := uniqueBit {fmt(t)} m n z _ hz (bwGraphPA total {fg} m n)
  have ew := uniqueBit {fmt(tab2)} {args} w _ hw (bwGraphPA total {g} {args})
  have he := congrFun (congrFun h ({a})) ({b})
  with_unfolding_all change {out} (cleanNatBitwise {fg} m n)={out} (cleanNatBitwise {g} {args}) at he
  exact ez.trans (({out}.inj he).trans ew.symm)

'''
  S+=body;cases.append(f'({c} h)')
 S+=f'theorem raw{op}ToCoded (h:Raw{op}) : Coded{op} := {pack4(cases)}\n'
 S+=f'theorem coded{op}ToRaw (h:Coded{op}) : Raw{op} := by\n  funext a b\n  cases a with\n'
 for i,ctorA in enumerate(['ofNat','negSucc']):
  S+=f'  | {ctorA} m =>\n    cases b with\n'
  for j,ctorB in enumerate(['ofNat','negSucc']):
   index=2*i+j;t=tables[index];sw=swaps[index];tag=tags[index];fg=generic(op,i,j,tag);g=opt(swp(t) if sw else t);args='n m' if sw else 'm n';out='Int.negSucc' if tag else 'Int.ofNat'
   S+=f'    | {ctorB} n =>\n      with_unfolding_all change {out} (cleanNatBitwise {fg} m n)={out} (cleanNatBitwise {g} {args})\n      exact congrArg {out} ({proj("h",index)} m n _ _ (bwGraphPA total {fg} m n) (bwGraphPA total {g} {args}))\n'
 S+=f'theorem semantic{op} : Raw{op} ↔ Coded{op} := ⟨raw{op}ToCoded,coded{op}ToRaw⟩\n\n'
S+='end Peanlib.SignedBitSemantic\n'
for n in ['laws','total','uniqueBit']+[n for op in ops for n in ['coded'+op,'raw'+op+'ToCoded','coded'+op+'ToRaw','semantic'+op]]:
 S+='#print axioms Peanlib.SignedBitSemantic.'+n+'\n'
(base/'SignedBitSemantic.lean').write_text(S,encoding='utf8')
print('generated native correspondence',len(S))
