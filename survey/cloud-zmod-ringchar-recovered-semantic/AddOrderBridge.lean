import Mathlib.Data.ZMod.Basic
import GraphHost
namespace Peanlib.RecoveredZModOrder
open Peanlib.Compare
abbrev NGcd (n a g:Nat) := nPair (nDvd g n) (nPair (nDvd g a) (∀ c, nDvd c n→nDvd c a→nDvd c g))
abbrev NIff (P Q:Prop) := nPair (P→Q) (Q→P)
abbrev OrdG (n a d:Nat) := ∀ k:Nat, NIff (nDvd n (k*a)) (nDvd d k)
abbrev Ord (n a d:Nat) := ∀ k:Nat, n∣k*a ↔ d∣k
abbrev ChG (n p:Nat) := ∀ k:Nat, NIff (nDvd p k) (nDvd n k)
abbrev Ch (n p:Nat) := ∀ k:Nat, p∣k ↔ n∣k

theorem ordIff (n a d:Nat) : OrdG n a d ↔ Ord n a d :=
  forall_congr' fun k => nBiIff (nDvdIff n (k*a)) (nDvdIff d k)
theorem chIff (n p:Nat) : ChG n p ↔ Ch n p :=
  forall_congr' fun k => nBiIff (nDvdIff p k) (nDvdIff n k)
theorem annihilator (n a k:Nat) : k • (a:ZMod n)=0 ↔ n∣k*a := by
  rw [nsmul_eq_mul,← Nat.cast_mul]
  exact ZMod.natCast_eq_zero_iff _ _
theorem orderIff (n a d:Nat) : addOrderOf (a:ZMod n)=d ↔ Ord n a d := by
  have hc (k:Nat) : addOrderOf (a:ZMod n)∣k ↔ n∣k*a :=
    addOrderOf_dvd_iff_nsmul_eq_zero.trans (annihilator n a k)
  constructor
  · intro h k
    rw [←h]
    exact (hc k).symm
  · intro h
    apply Nat.dvd_antisymm
    · exact (hc d).mpr ((h d).mpr (dvd_rfl))
    · exact (h _).mp ((hc _).mp (dvd_rfl))
end Peanlib.RecoveredZModOrder
#print axioms Peanlib.RecoveredZModOrder.ordIff
#print axioms Peanlib.RecoveredZModOrder.chIff
#print axioms Peanlib.RecoveredZModOrder.annihilator
#print axioms Peanlib.RecoveredZModOrder.orderIff
