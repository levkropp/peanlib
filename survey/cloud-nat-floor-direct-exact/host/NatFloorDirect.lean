-- Native PA-backed floor and ceiling finite discrete transport.
import MonotoneGap
import MonotoneResidual
import Mathlib.Algebra.Order.Floor.Defs
namespace Peanlib.NatFloorDirect
universe u
open Peanlib.MonotoneGap Peanlib.MonotoneResidual
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- All carrier operations, order laws and floor adjunctions are supplied by
-- the complete original Mathlib hypotheses. PA supplies finite Nat witnesses.
section Partial
variable {R:Type u} [Semiring R] [PartialOrder R] [FloorSemiring R]
private theorem castMonoCF : Monotone (Nat.cast : Nat→R) := by
  intro a b h
  obtain ⟨k,e⟩:=natGapLE h
  have hc : Nat.ceil (a:R)≤a := (FloorSemiring.gc_ceil (a:R) a).mpr (le_refl _)
  have hk : Nat.ceil (a:R)≤a+k:=Nat.le_trans hc (Nat.le_add_right _ _)
  exact (FloorSemiring.gc_ceil (a:R) b).mp (e ▸ hk)

private theorem castNonnegCF (n:Nat) : 0≤(n:R) := by
  have h:=castMonoCF (R:=R) (Nat.zero_le n)
  rw [Nat.cast_zero] at h
  exact h

private theorem castStepStrict (n:Nat) : (n:R)<(n+1:Nat) := by
  have h := castMonoCF (R:=R) (Nat.le_succ n)
  apply lt_of_le_of_ne h
  intro e
  have collapse : ∀ k:Nat, ((n+k:Nat):R)=(n:R) := by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Nat.add_succ,Nat.cast_succ,ih]
      have en:=e.symm
      rw [Nat.cast_succ] at en
      exact en
  let z:=Nat.floor (n:R)
  have hz : n+(z+1)≤z :=
    (FloorSemiring.gc_floor (castNonnegCF (R:=R) n)).mpr (le_of_eq (collapse (z+1)))
  exact Nat.not_succ_le_self z (Nat.le_trans (Nat.le_add_left (z+1) n) hz)

theorem floorSemiring_natCast_strictMono : StrictMono (Nat.cast : Nat→R) :=
  Peanlib.MonotoneGap.strictMono_nat_of_lt_succ (fun n=>castStepStrict (R:=R) n)

private theorem castLeCF {a b:Nat} : (a:R)≤b ↔ a≤b := by
  constructor
  · intro h
    cases natDiscrete a b with
    | inl h=>exact h
    | inr hn=>
      have hlt:b<a:=hn
      exact False.elim ((lt_iff_le_not_ge.mp (floorSemiring_natCast_strictMono (R:=R) hlt)).2 h)
  · intro h; exact castMonoCF (R:=R) h

private theorem castLtCF {a b:Nat} : (a:R)<b ↔ a<b := by
  constructor
  · intro h
    cases natDiscrete b a with
    | inl hba=>exact False.elim ((lt_iff_le_not_ge.mp h).2 (castMonoCF hba))
    | inr hlt=>exact hlt
  · intro h; exact floorSemiring_natCast_strictMono (R:=R) h

private theorem floorLowerCF {a:R}(ha:0≤a) : (Nat.floor a:R)≤a :=
  (FloorSemiring.gc_floor ha).mp (Nat.le_refl _)

private theorem ceilUpperCF (a:R) : a≤(Nat.ceil a:R) :=
  (FloorSemiring.gc_ceil a (Nat.ceil a)).mp (Nat.le_refl _)

theorem nat_le_floor {a:R}{n:Nat}(h:(n:R)≤a) : n≤Nat.floor a :=
  (FloorSemiring.gc_floor (le_trans (castNonnegCF n) h)).mpr h

private theorem floorCastCF (n:Nat) : Nat.floor (n:R)=n := by
  apply Nat.le_antisymm
  · exact castLeCF.mp (floorLowerCF (castNonnegCF n))
  · exact nat_le_floor (le_refl _)

private theorem ceilCastCF (n:Nat) : Nat.ceil (n:R)=n := by
  apply Nat.le_antisymm
  · exact (FloorSemiring.gc_ceil (n:R) n).mpr (le_refl _)
  · exact castLeCF.mp (ceilUpperCF (n:R))
end Partial

end Peanlib.NatFloorDirect
