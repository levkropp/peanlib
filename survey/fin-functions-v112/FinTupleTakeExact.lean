import FinTableBase
import Mathlib.Data.Fin.Tuple.Take
namespace Peanlib.FinTupleTakeExact
open Peanlib.FinTableBase
set_option linter.unusedVariables false
abbrev Cert:=∀ m n:Nat,NLe (m+1) (n+1) → NLe m n

def zeroIdx (n:Nat) : Fin (n+1):=⟨0,Nat.succ_pos n⟩
theorem ofFnLoopSucc {α:Type u} {n:Nat} (f:Fin (n+1)→α→α) (i:Nat) (hi:i+1≤n+1) (x:α):
 Fin.foldr.loop (n+1) f (i+1) hi x=f (zeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
 induction i generalizing x with
 | zero=>rfl
 | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
theorem ofFnSucc {α:Type u} {n:Nat} (f:Fin (n+1)→α):
 List.ofFn f = f (zeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
 ofFnLoopSucc (fun i x=>f i::x) n (Nat.le_refl _) []

theorem takeOfFn (c:Cert) {α:Type u} (m n:Nat) (h:m≤n) (v:Fin n→α): List.ofFn (Fin.take m h v)=(List.ofFn v).take m := by
 induction m generalizing n with
 | zero=>rfl
 | succ m ih=>
   cases n with
   | zero=>exact False.elim (Nat.not_succ_le_zero m h)
   | succ n=>
     have hsmall:m≤n:=(nLeIff _ _).mp (c m n ((nLeIff _ _).mpr h))
     rw [ofFnSucc,ofFnSucc]
     change v (zeroIdx n)::List.ofFn (Fin.take m hsmall (fun i:Fin n=>v i.succ)) = v (zeroIdx n)::(List.ofFn (fun i:Fin n=>v i.succ)).take m
     exact congrArg (List.cons _) (ih n hsmall _)

theorem ofFnGet {α:Type u} (l:List α):List.ofFn l.get=l := by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   rw [ofFnSucc]
   exact congrArg (List.cons a) ih

theorem takeGet (c:Cert) {α:Type u} (m:Nat) (l:List α) (h:m≤l.length):List.ofFn (Fin.take m h l.get)=l.take m :=
 (takeOfFn c m l.length h l.get).trans (congrArg (fun x:List α=>x.take m) (ofFnGet l))
end Peanlib.FinTupleTakeExact
#print axioms Peanlib.FinTupleTakeExact.ofFnLoopSucc
#print axioms Peanlib.FinTupleTakeExact.ofFnSucc
#print axioms Peanlib.FinTupleTakeExact.takeOfFn
#print axioms Peanlib.FinTupleTakeExact.ofFnGet
#print axioms Peanlib.FinTupleTakeExact.takeGet