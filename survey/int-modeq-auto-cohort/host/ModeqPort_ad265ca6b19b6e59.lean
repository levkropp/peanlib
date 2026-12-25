import IntCongrBridge
import ModeqReplay_ad265ca6b19b6e59
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_sub_modulus_mul_modeq_iff (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((Int.ModEq x0 (x1 - (x0 * x2)) x3) ↔ (Int.ModEq x0 x1 x3)) := by
  exact (stableIffBridge (modEqBridge (encode x0) (rawAdd (encode x1) (rawNeg (rawMul (encode x0) (encode x2)))) (encode x3) (decode_encode x0) (add_correct (encode x1) (rawNeg (rawMul (encode x0) (encode x2))) (decode_encode x1) (neg_correct (rawMul (encode x0) (encode x2)) (mul_correct (encode x0) (encode x2) (decode_encode x0) (decode_encode x2)))) (decode_encode x3)) (modEqBridge (encode x0) (encode x1) (encode x3) (decode_encode x0) (decode_encode x1) (decode_encode x3)) (stableModEq x0 (x1 - (x0 * x2)) x3) (stableModEq x0 x1 x3)).mp (Replay_modeq_auto_ad265ca6b19b6e59.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sub_modulus_mul_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_sub_modulus_mul_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.sub_modulus_mul_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_sub_modulus_mul_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.sub_modulus_mul_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.sub_modulus_mul_modEq_iff"
