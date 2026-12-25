import IntCongrBridge
import ModeqReplay_a44a3178a8cb66e6
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_mul_right__prime (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((Int.ModEq x0 x1 x2) → (Int.ModEq (x0 * x3) (x1 * x3) (x2 * x3))) := by
  exact (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (modEqBridge (rawMul (encode x0) (encode x3)) (rawMul (encode x1) (encode x3)) (rawMul (encode x2) (encode x3)) (mul_correct (encode x0) (encode x3) (decode_encode x0) (decode_encode x3)) (mul_correct (encode x1) (encode x3) (decode_encode x1) (decode_encode x3)) (mul_correct (encode x2) (encode x3) (decode_encode x2) (decode_encode x3)))).mp (Replay_modeq_auto_a44a3178a8cb66e6.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul_right'
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_right__prime
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul_right'"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_right__prime
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul_right': {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul_right'"
