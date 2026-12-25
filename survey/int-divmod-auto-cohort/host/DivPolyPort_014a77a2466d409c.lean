import IntDivGraph
import DivPolyReplay_014a77a2466d409c
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_mul_dvd_of_dvd_div (x0:Int) (x1:Int) (x2:Int) : ((x2 ∣ x1) → ((x0 ∣ (x1 / x2)) → ((x2 * x0) ∣ x1))) := by
  intro h0 h1
  exact (dvdBridge (rawMul (encode x2) (encode x0)) (encode x1) (mul_correct (encode x2) (encode x0) (decode_encode x2) (decode_encode x0)) (decode_encode x1)).mp (Replay_divpoly_auto_014a77a2466d409c.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x1 / x2)).pos (encode (x1 / x2)).neg ((eqBridge (encode x1) (rawMul (encode x2) (encode (x1 / x2))) (decode_encode x1) (mul_correct (encode x2) (encode (x1 / x2)) (decode_encode x2) (decode_encode (x1 / x2)))).mpr (edivExact x2 x1 h0)) ((dvdBridge (encode x0) (encode (x1 / x2)) (decode_encode x0) (decode_encode (x1 / x2))).mpr h1))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_dvd_of_dvd_div
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mul_dvd_of_dvd_div
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mul_dvd_of_dvd_div"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mul_dvd_of_dvd_div
  unless ax.isEmpty do throwError "Axioms in Int.mul_dvd_of_dvd_div: {ax}"
  logInfo "exact zero-axiom: Int.mul_dvd_of_dvd_div"
