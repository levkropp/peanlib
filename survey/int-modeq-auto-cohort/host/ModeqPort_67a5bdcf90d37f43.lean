import IntCongrBridge
import ModeqReplay_67a5bdcf90d37f43
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_add_mul_modulus_iff (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((Int.ModEq x0 x1 (x2 + (x3 * x0))) ↔ (Int.ModEq x0 x1 x2)) := by
  exact (stableIffBridge (modEqBridge (encode x0) (encode x1) (rawAdd (encode x2) (rawMul (encode x3) (encode x0))) (decode_encode x0) (decode_encode x1) (add_correct (encode x2) (rawMul (encode x3) (encode x0)) (decode_encode x2) (mul_correct (encode x3) (encode x0) (decode_encode x3) (decode_encode x0)))) (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (stableModEq x0 x1 (x2 + (x3 * x0))) (stableModEq x0 x1 x2)).mp (Replay_modeq_auto_67a5bdcf90d37f43.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_add_mul_modulus_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_mul_modulus_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_add_mul_modulus_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_mul_modulus_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_add_mul_modulus_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_add_mul_modulus_iff"
