import FinTableBase
import ModListScalar
import Mathlib.Order.Interval.Finset.Nat
namespace Peanlib.NatIntervalMod
open Peanlib.FinTableBase
abbrev ModRel (m x y:Nat) := NEx fun u=>NEx fun v=>x+m*u=y+m*v
abbrev ModLaw := ∀ m n x y:Nat,NLe n x→NLt x (n+m)→NLe n y→NLt y (n+m)→ModRel m x y→x=y

theorem bounds (a k x:Nat) (h:x∈List.range' a k) : a≤x ∧ x<a+k := by
  induction k generalizing a with
  | zero=>exact False.elim (nomatch h)
  | succ k ih=>
    change x∈a::List.range' (a+1) k at h
    cases h with
    | head=>exact ⟨Nat.le_refl _,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    | tail _ hx=>
      obtain ⟨hl,hu⟩:=ih (a+1) hx
      exact ⟨Nat.le_trans (Nat.le_succ _) hl,(Nat.add_right_comm a 1 k) ▸ hu⟩

theorem injOn (c:ModLaw) (n m:Nat) : ∀ ⦃x:Nat⦄,x∈List.range' n (n+m-n)→∀ ⦃y:Nat⦄,y∈List.range' n (n+m-n)→x%m=y%m→x=y := by
  intro x hx y hy e
  rw [undo n m] at hx hy
  obtain ⟨xl,xu⟩:=bounds n m x hx
  obtain ⟨yl,yu⟩:=bounds n m y hy
  exact c m n x y ((nLeIff _ _).mpr xl) ((nLtIff _ _).mpr xu) ((nLeIff _ _).mpr yl) ((nLtIff _ _).mpr yu) ((Peanlib.Compare.nModEqIff m x y).mpr e)
end Peanlib.NatIntervalMod
#print axioms Peanlib.NatIntervalMod.bounds
#print axioms Peanlib.NatIntervalMod.injOn