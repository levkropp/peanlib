import IntDivGraph
import DivPolyReplay_9c77d99927fe73a3
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_eq_mul_div_of_mul_eq_mul_of_dvd_left (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((¬ (x1 = (0:Int))) → ((x1 ∣ x2) → (((x1 * x0) = (x2 * x3)) → (x0 = ((x2 / x1) * x3))))) := by
  intro h0 h1 h2
  exact (eqBridge (encode x0) (rawMul (encode (x2 / x1)) (encode x3)) (decode_encode x0) (mul_correct (encode (x2 / x1)) (encode x3) (decode_encode (x2 / x1)) (decode_encode x3))).mp (Replay_divpoly_auto_9c77d99927fe73a3.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode (x2 / x1)).pos (encode (x2 / x1)).neg ((eqBridge (encode x2) (rawMul (encode x1) (encode (x2 / x1))) (decode_encode x2) (mul_correct (encode x1) (encode (x2 / x1)) (decode_encode x1) (decode_encode (x2 / x1)))).mpr (edivExact x1 x2 h1)) ((not_congr (eqBridge (encode x1) (natCode 0) (decode_encode x1) (natCode_correct 0))).mpr h0) ((eqBridge (rawMul (encode x1) (encode x0)) (rawMul (encode x2) (encode x3)) (mul_correct (encode x1) (encode x0) (decode_encode x1) (decode_encode x0)) (mul_correct (encode x2) (encode x3) (decode_encode x2) (decode_encode x3))).mpr h2))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_mul_div_of_mul_eq_mul_of_dvd_left
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_eq_mul_div_of_mul_eq_mul_of_dvd_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.eq_mul_div_of_mul_eq_mul_of_dvd_left"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_eq_mul_div_of_mul_eq_mul_of_dvd_left
  unless ax.isEmpty do throwError "Axioms in Int.eq_mul_div_of_mul_eq_mul_of_dvd_left: {ax}"
  logInfo "exact zero-axiom: Int.eq_mul_div_of_mul_eq_mul_of_dvd_left"
