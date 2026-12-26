import FinTupleAntiExact
namespace Peanlib.FinTupleAntiSmall
open Peanlib.FinTableBase Peanlib.FinTupleCons Peanlib.FinTupleAntiExact
set_option linter.unusedVariables false
abbrev SkipLaw:=∀ m n d:Nat,NLe (m+1) n→m+d=n→NLt 0 d
abbrev SmallCert:=NPair Cert SkipLaw
theorem prior (c:SmallCert):Cert:=fun no=>c (fun p _=>p no)
theorem skipLaw (c:SmallCert):SkipLaw:=fun m n d h e hd=>c (fun _ law=>law m n d h e hd)

def oneTuple (i:Nat):Fin 1→Nat:=consCF (α:=fun _=>Nat) i ![]
def twoTuple (p:Nat×Nat):Fin 2→Nat:=consCF (α:=fun _=>Nat) p.1 (oneTuple p.2)

theorem flatMapMap {α β γ:Type*} (l:List α) (f:α→β) (g:β→List γ):(l.map f).flatMap g=l.flatMap (fun x=>g (f x)) := by
 induction l with
 | nil=>rfl
 | cons a l ih=>exact congrArg (List.append (g (f a))) ih

def blockOne (n i:Nat):List (Fin 1→Nat):=(antiCF 0 (n-i)).map fun x=>consCF (α:=fun _=>Nat) i x

theorem noBlockBefore (c:SmallCert) {n i:Nat} (h:i<n):blockOne n i=[] := by
 have hd:i+(n-i)=n:=Peanlib.FinTupleIndex.addSub (Nat.le_of_lt h)
 have nz:n-i≠0:=Nat.ne_of_gt ((nLtIff _ _).mp (skipLaw c i n (n-i) ((nLeIff _ _).mpr h) hd))
 unfold blockOne
 cases e:n-i with
 | zero=>exact False.elim (nz e)
 | succ d=>rfl

theorem rangeLoopSkip (c:SmallCert) (m n:Nat) (h:m≤n) (acc:List Nat):
 (List.range.loop m acc).flatMap (blockOne n)=acc.flatMap (blockOne n) := by
 induction m generalizing acc with
 | zero=>rfl
 | succ m ih=>
   change (List.range.loop m (m::acc)).flatMap (blockOne n)=acc.flatMap (blockOne n)
   rw [ih (Nat.le_trans (Nat.le_succ _) h)]
   change blockOne n m++acc.flatMap (blockOne n)=acc.flatMap (blockOne n)
   exact congrArg (fun x=>x++acc.flatMap (blockOne n)) (noBlockBefore c h)

theorem antiOne (c:SmallCert) (n:Nat):antiCF 1 n=[oneTuple n] := by
 change ((List.range (n+1)).map fun i=>(i,n-i)).flatMap (fun ni=>(antiCF 0 ni.2).map fun x=>consCF (α:=fun _=>Nat) ni.1 x)=[oneTuple n]
 rw [flatMapMap]
 change (List.range.loop n [n]).flatMap (blockOne n)=[oneTuple n]
 rw [rangeLoopSkip c n n (Nat.le_refl n)]
 change blockOne n n++[]=[oneTuple n]
 unfold blockOne
 rw [Nat.sub_self]
 rfl

theorem flatSingletonMap {α β:Type*} (l:List α) (f:α→List β) (g:α→β) (h:∀x,f x=[g x]):l.flatMap f=l.map g := by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   change f a++l.flatMap f=g a::l.map g
   rw [h,ih]
   rfl

theorem antiTwo (c:SmallCert) (n:Nat):antiCF 2 n=(List.Nat.antidiagonal n).map twoTuple := by
 change (List.Nat.antidiagonal n).flatMap (fun p=>(antiCF 1 p.2).map fun x=>consCF (α:=fun _=>Nat) p.1 x)=(List.Nat.antidiagonal n).map twoTuple
 apply flatSingletonMap
 intro p
 rw [antiOne c]
 rfl

theorem antiOneMulti (c:SmallCert) (n:Nat):((antiCF 1 n):Multiset (Fin 1→Nat))=([oneTuple n]:List (Fin 1→Nat)) := congrArg (fun l:List (Fin 1→Nat)=>(l:Multiset (Fin 1→Nat))) (antiOne c n)
theorem antiTwoMulti (c:SmallCert) (n:Nat):((antiCF 2 n):Multiset (Fin 2→Nat))=((List.Nat.antidiagonal n).map twoTuple:List (Fin 2→Nat)) := congrArg (fun l:List (Fin 2→Nat)=>(l:Multiset (Fin 2→Nat))) (antiTwo c n)
end Peanlib.FinTupleAntiSmall
#print axioms Peanlib.FinTupleAntiSmall.prior
#print axioms Peanlib.FinTupleAntiSmall.skipLaw
#print axioms Peanlib.FinTupleAntiSmall.oneTuple
#print axioms Peanlib.FinTupleAntiSmall.twoTuple
#print axioms Peanlib.FinTupleAntiSmall.flatMapMap
#print axioms Peanlib.FinTupleAntiSmall.blockOne
#print axioms Peanlib.FinTupleAntiSmall.noBlockBefore
#print axioms Peanlib.FinTupleAntiSmall.rangeLoopSkip
#print axioms Peanlib.FinTupleAntiSmall.antiOne
#print axioms Peanlib.FinTupleAntiSmall.flatSingletonMap
#print axioms Peanlib.FinTupleAntiSmall.antiTwo
#print axioms Peanlib.FinTupleAntiSmall.antiOneMulti
#print axioms Peanlib.FinTupleAntiSmall.antiTwoMulti