import Replay
import PowerTable
import Mathlib.Order.Monotone.Basic
namespace Peanlib.NatPowerMonotone
open Peanlib.CloudPowerTable
abbrev MonoLaw := ∀ a b m n x y:Nat,
  a≠0→b≠0→NLe a b→NLe m n→PowPA a m x→PowPA b n y→NLe x y
abbrev StrictLaw := ∀ a b x y:Nat,
  a≠0→b≠0→NLt a b→PowPA a a x→PowPA b b y→NLt x y
abbrev Bundle := NPair AppendLaw (NPair MonoLaw StrictLaw)
theorem bundle : Bundle := Replay.exportedNegative

-- Native observers are only the two coordinate projections.
-- All exponent monotonicity and strictness comes from the bundled PA proof.
theorem powMonotoneOn :
    ∀ ⦃p : Nat × Nat⦄, p.1 ≠ 0 → ∀ ⦃q : Nat × Nat⦄, q.1 ≠ 0 →
      (p.1 ≤ q.1 ∧ p.2 ≤ q.2) → Nat.pow p.1 p.2 ≤ Nat.pow q.1 q.2 := by
  intro p hp q hq h
  apply Decidable.byContradiction
  intro no
  apply bundle
  intro app laws
  apply laws
  intro mono _
  apply no
  exact (nLeIff _ _).mp (mono p.1 q.1 p.2 q.2 _ _ hp hq
    ((nLeIff _ _).mpr h.1) ((nLeIff _ _).mpr h.2)
    (powerWitness app p.1 p.2) (powerWitness app q.1 q.2))

theorem powSelfStrictMonoOn :
    ∀ ⦃a : Nat⦄, a ≠ 0 → ∀ ⦃b : Nat⦄, b ≠ 0 →
      a < b → Nat.pow a a < Nat.pow b b := by
  intro a ha b hb h
  apply Decidable.byContradiction
  intro no
  apply bundle
  intro app laws
  apply laws
  intro _ strict
  apply no
  exact (nLtIff _ _).mp (strict a b _ _ ha hb ((nLtIff _ _).mpr h)
    (powerWitness app a a) (powerWitness app b b))
end Peanlib.NatPowerMonotone
#print axioms Peanlib.NatPowerMonotone.powMonotoneOn
#print axioms Peanlib.NatPowerMonotone.powSelfStrictMonoOn
