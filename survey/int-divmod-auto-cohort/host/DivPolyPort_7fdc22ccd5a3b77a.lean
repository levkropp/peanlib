import IntDivGraph
import DivPolyReplay_7fdc22ccd5a3b77a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_dvd_mul_of_div_dvd (x0:Int) (x1:Int) (x2:Int) : ((x1 ∣ x0) → (((x0 / x1) ∣ x2) → (x0 ∣ (x1 * x2)))) := by
  intro h0 h1
  exact (dvdBridge (encode x0) (rawMul (encode x1) (encode x2)) (decode_encode x0) (mul_correct (encode x1) (encode x2) (decode_encode x1) (decode_encode x2))).mp (Replay_divpoly_auto_7fdc22ccd5a3b77a.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x0 / x1)).pos (encode (x0 / x1)).neg ((eqBridge (encode x0) (rawMul (encode x1) (encode (x0 / x1))) (decode_encode x0) (mul_correct (encode x1) (encode (x0 / x1)) (decode_encode x1) (decode_encode (x0 / x1)))).mpr (edivExact x1 x0 h0)) ((dvdBridge (encode (x0 / x1)) (encode x2) (decode_encode (x0 / x1)) (decode_encode x2)).mpr h1))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.dvd_mul_of_div_dvd
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_dvd_mul_of_div_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.dvd_mul_of_div_dvd"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_dvd_mul_of_div_dvd
  unless ax.isEmpty do throwError "Axioms in Int.dvd_mul_of_div_dvd: {ax}"
  logInfo "exact zero-axiom: Int.dvd_mul_of_div_dvd"
