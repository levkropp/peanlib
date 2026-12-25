import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import IntMagnitudeBridge
import AbsSubReplay_0c422c920342bfac
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem abssub_auto_int_natabs_sub_ne_zero_iff (a b:Int) : (a-b).natAbs≠0 ↔ a≠b := by
  let X:=rawAdd (encode a) (rawNeg (encode b))
  let C:=encode (a-b)
  have hg : Eqv X C := (eqv_iff _ _).mpr ((add_correct _ _ (decode_encode a) (neg_correct _ (decode_encode b))).trans (decode_encode (a-b)).symm)
  have hm : (a-b).natAbs=C.pos+C.neg := (congrArg Int.natAbs (decode_encode (a-b)).symm).trans (natAbs_correct C (encode_normal (a-b)))
  have E : X.pos=X.neg ↔ a=b := eqBridge (encode a) (encode b) (decode_encode a) (decode_encode b)
  have right := not_congr E
  have left : (¬(C.pos+C.neg=0)) ↔ (a-b).natAbs≠0 := by rw [hm]
  have H := Replay_abssub_auto_0c422c920342bfac.exportedNegative X.pos X.neg C.pos C.neg (encode_normal (a-b)) hg
  apply Decidable.byContradiction
  intro no
  exact H (fun f _ => no ((stableIffBridge left right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp f))

theorem abssub_auto_int_natabs_sub_pos_iff (a b:Int) : 0<(a-b).natAbs ↔ a≠b := by
  let X:=rawAdd (encode a) (rawNeg (encode b))
  let C:=encode (a-b)
  have hg : Eqv X C := (eqv_iff _ _).mpr ((add_correct _ _ (decode_encode a) (neg_correct _ (decode_encode b))).trans (decode_encode (a-b)).symm)
  have hm : (a-b).natAbs=C.pos+C.neg := (congrArg Int.natAbs (decode_encode (a-b)).symm).trans (natAbs_correct C (encode_normal (a-b)))
  have E : X.pos=X.neg ↔ a=b := eqBridge (encode a) (encode b) (decode_encode a) (decode_encode b)
  have right := not_congr E
  have left : (¬∀ w:Nat, 1+w=C.pos+C.neg → False) ↔ 0<(a-b).natAbs := by
    refine (negLeIff 1 _).trans ?_
    rw [hm]
    exact Iff.rfl
  have H := Replay_abssub_auto_0c422c920342bfac.exportedNegative X.pos X.neg C.pos C.neg (encode_normal (a-b)) hg
  apply Decidable.byContradiction
  intro no
  exact H (fun _ f => no ((stableIffBridge left right (fun h=>Decidable.byContradiction h) (fun h=>Decidable.byContradiction h)).mp f))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_sub_ne_zero_iff
  let t ← getConstInfo ``Peanlib.SignedMagnitude.abssub_auto_int_natabs_sub_ne_zero_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_sub_ne_zero_iff"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.abssub_auto_int_natabs_sub_ne_zero_iff
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_sub_ne_zero_iff: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_sub_ne_zero_iff"
  let s ← getConstInfo ``Int.natAbs_sub_pos_iff
  let t ← getConstInfo ``Peanlib.SignedMagnitude.abssub_auto_int_natabs_sub_pos_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.natAbs_sub_pos_iff"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.abssub_auto_int_natabs_sub_pos_iff
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_sub_pos_iff: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_sub_pos_iff"
