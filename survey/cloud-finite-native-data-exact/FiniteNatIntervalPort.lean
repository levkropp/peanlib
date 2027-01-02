import FiniteSumPort
import Mathlib.Data.Set.Finite.Basic
namespace Peanlib.CloudFiniteNatInterval
open Peanlib.CloudFiniteSum
abbrev LtBound (n:Nat) := {i:Nat // i<n}
abbrev LeBound (n:Nat) := {i:Nat // i≤n}
private theorem transfer {A B:Type} (h:Finite A) (e:B≃A) : Finite B := by
  cases h with
  | @intro n f => exact ⟨⟨fun x=>f.toFun (e.toFun x),fun i=>e.invFun (f.invFun i),
    fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
    fun i=>(congrArg f.toFun (e.right_inv (f.invFun i))).trans (f.right_inv i)⟩⟩
private def encLower (n:Nat) (i:LtBound n.succ) : LtBound n ⊕ Unit :=
  if hi:i.val<n then .inl ⟨i.val,hi⟩ else .inr ()
private def decLower (n:Nat) : (LtBound n ⊕ Unit) → LtBound n.succ
  | .inl i => ⟨i.val,Nat.lt_succ_of_lt i.property⟩
  | .inr _ => ⟨n,Nat.lt_succ_self n⟩
private def splitLower (n:Nat) : LtBound n.succ ≃ (LtBound n ⊕ Unit) where
  toFun := encLower n
  invFun := decLower n
  left_inv := by
    intro i
    unfold encLower
    by_cases hi:i.val<n
    · rw [dif_pos hi];exact Subtype.ext rfl
    · rw [dif_neg hi]
      exact Subtype.ext (Nat.le_antisymm (Nat.le_of_not_gt hi) (Nat.le_of_lt_succ i.property))
  right_inv := by
    intro x
    cases x with
    | inl i=>
      change (if hi:i.val<n then Sum.inl (⟨i.val,hi⟩:LtBound n) else Sum.inr ())=Sum.inl i
      rw [dif_pos i.property]
    | inr u=>
      cases u
      change (if hi:n<n then Sum.inl (⟨n,hi⟩:LtBound n) else Sum.inr ())=Sum.inr ()
      rw [dif_neg (Nat.lt_irrefl n)]
private theorem finiteUnit : Finite Unit := by
  exact ⟨⟨fun _=>⟨0,Nat.succ_pos 0⟩,fun _=>(),fun u=>by cases u;rfl,
    fun i=>Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)⟩⟩
theorem finiteLt (n:Nat) : Finite (LtBound n) := by
  induction n with
  | zero =>
    exact @Finite.intro _ 0 ⟨fun i=>⟨i.val,i.property⟩,fun i=>⟨i.val,i.isLt⟩,
      fun i=>Subtype.ext rfl,fun i=>Fin.ext rfl⟩
  | succ n ih =>
    exact transfer (@finiteSum (LtBound n) Unit ih finiteUnit) (splitLower n)
private def leLt (n:Nat) : LeBound n ≃ LtBound n.succ :=
  ⟨fun x=>⟨x.val,Nat.lt_succ_of_le x.property⟩,fun x=>⟨x.val,Nat.le_of_lt_succ x.property⟩,
   fun x=>Subtype.ext rfl,fun x=>Subtype.ext rfl⟩
theorem finiteLe (n:Nat) : Finite (LeBound n) := transfer (finiteLt n.succ) (leLt n)
#print axioms finiteLt
#print axioms finiteLe
end Peanlib.CloudFiniteNatInterval
