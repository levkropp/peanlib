import IntCongrBridge
import CancelReplay_c170c76d8b894a99
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_cancel_int_modeq_mul_left_cancel_iff__prime (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((¬ (x3 = (0:Int))) → ((Int.ModEq (x3 * x0) (x3 * x1) (x3 * x2)) ↔ (Int.ModEq x0 x1 x2))) := by
  exact (congrImp (not_congr (eqBridge (encode x3) (natCode 0) (decode_encode x3) (natCode_correct 0))) (stableIffBridge (modEqBridge (rawMul (encode x3) (encode x0)) (rawMul (encode x3) (encode x1)) (rawMul (encode x3) (encode x2)) (mul_correct (encode x3) (encode x0) (decode_encode x3) (decode_encode x0)) (mul_correct (encode x3) (encode x1) (decode_encode x3) (decode_encode x1)) (mul_correct (encode x3) (encode x2) (decode_encode x3) (decode_encode x2))) (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (stableModEq (x3 * x0) (x3 * x1) (x3 * x2)) (stableModEq x0 x1 x2))).mp (Replay_modeq_cancel_c170c76d8b894a99.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul_left_cancel_iff'
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_cancel_int_modeq_mul_left_cancel_iff__prime
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul_left_cancel_iff'"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_cancel_int_modeq_mul_left_cancel_iff__prime
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul_left_cancel_iff': {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul_left_cancel_iff'"
