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
import AbsModReplay_486f80f881923fe8
import Lean.Util.CollectAxioms
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem absmod_auto_int_modeq_natabs : ∀ (n a b:Int), Int.ModEq (n.natAbs:Int) a b ↔ Int.ModEq n a b := by
  intro n a b
  
  cases n with
  | ofNat m =>
    have H := Replay_absmod_auto_486f80f881923fe8.exportedNegative m (encode a).pos (encode a).neg (encode b).pos (encode b).neg
    let e := modEqBridge (natCode m) (encode a) (encode b) (natCode_correct m) (decode_encode a) (decode_encode b)
    apply Decidable.byContradiction
    intro no
    exact H (fun p _ => no ((stableIffBridge e e (stableModEq _ _ _) (stableModEq _ _ _)).mp p))
  | negSucc m =>
    have H := Replay_absmod_auto_486f80f881923fe8.exportedNegative (m+1) (encode a).pos (encode a).neg (encode b).pos (encode b).neg
    let e := modEqBridge (natCode (m+1)) (encode a) (encode b) (natCode_correct _) (decode_encode a) (decode_encode b)
    let f := modEqBridge (rawNeg (natCode (m+1))) (encode a) (encode b) (Peanis.Analysis.Difference.neg m) (decode_encode a) (decode_encode b)
    apply Decidable.byContradiction
    intro no
    exact H (fun _ p => no ((stableIffBridge e f (stableModEq _ _ _) (stableModEq _ _ _)).mp p))

theorem absmod_auto_int_modeq_abs : ∀ (n a b:Int), Int.ModEq (iabs n) a b ↔ Int.ModEq n a b := by
  intro n a b
  rw [iabsMagnitude]
  cases n with
  | ofNat m =>
    have H := Replay_absmod_auto_486f80f881923fe8.exportedNegative m (encode a).pos (encode a).neg (encode b).pos (encode b).neg
    let e := modEqBridge (natCode m) (encode a) (encode b) (natCode_correct m) (decode_encode a) (decode_encode b)
    apply Decidable.byContradiction
    intro no
    exact H (fun p _ => no ((stableIffBridge e e (stableModEq _ _ _) (stableModEq _ _ _)).mp p))
  | negSucc m =>
    have H := Replay_absmod_auto_486f80f881923fe8.exportedNegative (m+1) (encode a).pos (encode a).neg (encode b).pos (encode b).neg
    let e := modEqBridge (natCode (m+1)) (encode a) (encode b) (natCode_correct _) (decode_encode a) (decode_encode b)
    let f := modEqBridge (rawNeg (natCode (m+1))) (encode a) (encode b) (Peanis.Analysis.Difference.neg m) (decode_encode a) (decode_encode b)
    apply Decidable.byContradiction
    intro no
    exact H (fun _ p => no ((stableIffBridge e f (stableModEq _ _ _) (stableModEq _ _ _)).mp p))
end Peanlib.SignedMagnitude

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_natAbs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absmod_auto_int_modeq_natabs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_natAbs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absmod_auto_int_modeq_natabs
  unless ax.isEmpty do throwError "Axioms in Int.modEq_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.modEq_natAbs"
  let s ← getConstInfo ``Int.modEq_abs
  let t ← getConstInfo ``Peanlib.SignedMagnitude.absmod_auto_int_modeq_abs
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_abs"
  let ax ← collectAxioms ``Peanlib.SignedMagnitude.absmod_auto_int_modeq_abs
  unless ax.isEmpty do throwError "Axioms in Int.modEq_abs: {ax}"
  logInfo "exact zero-axiom: Int.modEq_abs"
