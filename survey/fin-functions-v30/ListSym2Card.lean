import ListChooseShape
import Mathlib.Data.List.Sym
namespace Peanlib.ListSym2Card
open Peanlib.FinTableBase
open Peanlib.ListChooseShape
theorem mapLen {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem appendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem oneGraph (cert:Cert) (n:Nat) : ChooseGraph n 1 n := by
  induction n with
  | zero => exact empty cert 0 1 ((nLtIff _ _).mpr (Nat.succ_pos _))
  | succ n ih =>
    have e := pascal cert n 0 1 n (first cert n) ih
    exact Eq.mp (congrArg (ChooseGraph (n+1) 1) (Nat.add_comm 1 n)) e
theorem symGraph (cert:Cert) {α:Type u} (l:List α) : ChooseGraph (l.length+1) 2 l.sym2.length := by
  induction l with
  | nil => exact empty cert 1 2 ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  | cons a l ih =>
    have e := pascal cert (l.length+1) 1 (l.length+1) l.sym2.length (oneGraph cert (l.length+1)) ih
    have shape : (a::l).sym2.length=(l.length+1)+l.sym2.length := by
      change (((a::l).map (fun y=>s(a,y)))++l.sym2).length=_
      rw [appendLen,mapLen]
      rfl
    exact Eq.mp (congrArg (ChooseGraph (l.length+1+1) 2) shape.symm) e
theorem symLength (cert:Cert) {α:Type u} (l:List α) : l.sym2.length=Nat.choose (l.length+1) 2 :=
  unique cert (l.length+1) 2 _ _ (symGraph cert l) (nativeGraph cert (l.length+1) 2)
end Peanlib.ListSym2Card
#print axioms Peanlib.ListSym2Card.mapLen
#print axioms Peanlib.ListSym2Card.appendLen
#print axioms Peanlib.ListSym2Card.oneGraph
#print axioms Peanlib.ListSym2Card.symGraph
#print axioms Peanlib.ListSym2Card.symLength

