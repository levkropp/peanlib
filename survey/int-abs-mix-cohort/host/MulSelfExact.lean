import Mathlib.Data.Int.Order.Lemmas
import IntMagnitudeBridge
import IntMoreReplays
import Mathlib.Data.Int.NatAbs
import Lean.Util.CollectAxioms

namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedDiv

theorem mulSelfMagnitude (a:Int) : a*a = ((a.natAbs*a.natAbs:Nat):Int) := by
  cases a <;> rfl

theorem castLeMag (a b:Nat) : a≤b ↔ (a:Int)≤(b:Int) := by
  have H := (le_iff (natCode a) (natCode b))
  rw [natCode_correct,natCode_correct] at H
  change (a+0≤0+b) ↔ _ at H
  rw [Nat.add_zero,Nat.zero_add] at H
  exact H

theorem magnitude_mul_self_eq (a b:Int) : a.natAbs=b.natAbs ↔ a*a=b*b := by
  rw [mulSelfMagnitude a,mulSelfMagnitude b]
  have left : (a.natAbs=b.natAbs) ↔ a.natAbs=b.natAbs := Iff.rfl
  have right : a.natAbs*a.natAbs=b.natAbs*b.natAbs ↔
      ((a.natAbs*a.natAbs:Nat):Int)=((b.natAbs*b.natAbs:Nat):Int) :=
    ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  exact (stableIffBridge left right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp
    (Replay_int_two_square_eq_iff.exportedNegative a.natAbs b.natAbs)

theorem magnitude_mul_self_le (a b:Int) : a.natAbs≤b.natAbs ↔ a*a≤b*b := by
  rw [mulSelfMagnitude a,mulSelfMagnitude b]
  have right := (negLeIff (a.natAbs*a.natAbs) (b.natAbs*b.natAbs)).trans (castLeMag _ _)
  exact (stableIffBridge (negLeIff _ _) right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp
    (Replay_int_two_square_le_iff.exportedNegative a.natAbs b.natAbs)

theorem magnitude_mul_self_lt (a b:Int) : a.natAbs<b.natAbs ↔ a*a<b*b := by
  rw [mulSelfMagnitude a,mulSelfMagnitude b]
  have left := negLeIff a.natAbs.succ b.natAbs
  have right := (negLeIff (a.natAbs*a.natAbs).succ (b.natAbs*b.natAbs)).trans (intNatLt).symm
  exact (stableIffBridge left right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp
    (Replay_int_two_square_lt_iff.exportedNegative a.natAbs b.natAbs)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let pairs : Array (Name × Name) := #[
    (`Int.natAbs_eq_iff_mul_self_eq,`Peanlib.SignedMagnitude.magnitude_mul_self_eq),
    (`Int.natAbs_le_iff_mul_self_le,`Peanlib.SignedMagnitude.magnitude_mul_self_le),
    (`Int.natAbs_lt_iff_mul_self_lt,`Peanlib.SignedMagnitude.magnitude_mul_self_lt)]
  for (src,proof) in pairs do
    let raw ← getConstInfo src
    let saved ← getConstInfo proof
    unless ← isDefEq raw.type saved.type do throwError "type mismatch: {src}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    logInfo m!"exact zero-axiom: {src}"
#print axioms Peanlib.SignedMagnitude.mulSelfMagnitude
#print axioms Peanlib.SignedMagnitude.castLeMag
