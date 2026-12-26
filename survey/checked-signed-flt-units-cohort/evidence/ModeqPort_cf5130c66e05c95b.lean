import IntCongrBridge
import ModeqReplay_cf5130c66e05c95b
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_mul (x0:Int) (x1:Int) (x2:Int) (x3:Int) (x4:Int) : ((Int.ModEq x0 x1 x2) → ((Int.ModEq x0 x3 x4) → (Int.ModEq x0 (x1 * x3) (x2 * x4)))) := by
  exact (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (congrImp (modEqBridge (encode x0) (encode x3) (encode x4) (decode_encode x0) (decode_encode x3) (decode_encode x4)) (modEqBridge (encode x0) (rawMul (encode x1) (encode x3)) (rawMul (encode x2) (encode x4)) (decode_encode x0) (mul_correct (encode x1) (encode x3) (decode_encode x1) (decode_encode x3)) (mul_correct (encode x2) (encode x4) (decode_encode x2) (decode_encode x4))))).mp (Replay_modeq_auto_cf5130c66e05c95b.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode x4).pos (encode x4).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul"
