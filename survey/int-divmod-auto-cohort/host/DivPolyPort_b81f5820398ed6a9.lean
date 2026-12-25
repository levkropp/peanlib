import IntDivGraph
import DivPolyReplay_b81f5820398ed6a9
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_mod_mul_right_mod (x0:Int) (x1:Int) (x2:Int) : (((x0 % (x1 * x2)) % x1) = (x0 % x1)) := by

  exact (modEqBridge (encode x1) (encode (x0 % (x1 * x2))) (encode x0) (decode_encode x1) (decode_encode (x0 % (x1 * x2))) (decode_encode x0)).mp (Replay_divpoly_auto_b81f5820398ed6a9.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x0 / (x1 * x2))).pos (encode (x0 / (x1 * x2))).neg (encode (x0 % (x1 * x2))).pos (encode (x0 % (x1 * x2))).neg ((eqBridge (encode x0) (rawAdd (encode (x0 % (x1 * x2))) (rawMul (rawMul (encode x1) (encode x2)) (encode (x0 / (x1 * x2))))) (decode_encode x0) (add_correct (encode (x0 % (x1 * x2))) (rawMul (rawMul (encode x1) (encode x2)) (encode (x0 / (x1 * x2)))) (decode_encode (x0 % (x1 * x2))) (mul_correct (rawMul (encode x1) (encode x2)) (encode (x0 / (x1 * x2))) (mul_correct (encode x1) (encode x2) (decode_encode x1) (decode_encode x2)) (decode_encode (x0 / (x1 * x2)))))).mpr (edivDecompose x0 (x1 * x2))))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mod_mul_right_mod
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mod_mul_right_mod
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mod_mul_right_mod"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mod_mul_right_mod
  unless ax.isEmpty do throwError "Axioms in Int.mod_mul_right_mod: {ax}"
  logInfo "exact zero-axiom: Int.mod_mul_right_mod"
