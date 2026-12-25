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
import AbsDvdSupport
import AbsDvdReplay_87db81394b30ea2b
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absdvd_auto_int_abs_sub_lt_of_lt_lt : ∀ (z a b:Nat), a<z → b<z → iabs ((b:Int)-(a:Int))<(z:Int) := by
  intro z a b ha hb
  let X:=(b:Int)-(a:Int)
  let C:=encode X
  have E : Eqv (rawAdd (natCode b) (rawNeg (natCode a))) C :=
    (eqv_iff _ _).mpr ((add_correct _ _ (natCode_correct b) (neg_correct _ (natCode_correct a))).trans (decode_encode X).symm)
  change (b+0)+C.neg=(0+a)+C.pos at E
  rw [Nat.add_zero,Nat.zero_add] at E
  have hm : X.natAbs=C.pos+C.neg := (congrArg Int.natAbs (decode_encode X).symm).trans (natAbs_correct C (encode_normal X))
  have H := Replay_absdvd_auto_87db81394b30ea2b.exportedNegative b a z C.pos C.neg ((negLeIff _ _).mpr hb) ((negLeIff _ _).mpr ha) (encode_normal X) E
  change iabs X < (z:Int)
  rw [iabsMagnitude,hm]
  exact intNatLt.mpr ((negLeIff _ _).mp H)
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_sub_lt_of_lt_lt
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absdvd_auto_int_abs_sub_lt_of_lt_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.abs_sub_lt_of_lt_lt"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absdvd_auto_int_abs_sub_lt_of_lt_lt
  unless ax.isEmpty do throwError "Axioms in Int.abs_sub_lt_of_lt_lt: {ax}"
  logInfo "exact zero-axiom: Int.abs_sub_lt_of_lt_lt"
