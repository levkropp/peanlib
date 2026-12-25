import IntDivGraph
import DivPolyReplay_1e9c2f9b3482714a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_div_dvd_iff_dvd_mul (x0:Int) (x1:Int) (x2:Int) : ((x1 ∣ x0) → ((¬ (x1 = (0:Int))) → (((x0 / x1) ∣ x2) ↔ (x0 ∣ (x1 * x2))))) := by
  intro h0 h1
  exact (stableIffBridge (dvdBridge (encode (x0 / x1)) (encode x2) (decode_encode (x0 / x1)) (decode_encode x2)) (dvdBridge (encode x0) (rawMul (encode x1) (encode x2)) (decode_encode x0) (mul_correct (encode x1) (encode x2) (decode_encode x1) (decode_encode x2))) (stableDvd (x0 / x1) x2) (stableDvd x0 (x1 * x2))).mp (Replay_divpoly_auto_1e9c2f9b3482714a.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x0 / x1)).pos (encode (x0 / x1)).neg ((eqBridge (encode x0) (rawMul (encode x1) (encode (x0 / x1))) (decode_encode x0) (mul_correct (encode x1) (encode (x0 / x1)) (decode_encode x1) (decode_encode (x0 / x1)))).mpr (edivExact x1 x0 h0)) ((not_congr (eqBridge (encode x1) (natCode 0) (decode_encode x1) (natCode_correct 0))).mpr h1))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_dvd_iff_dvd_mul
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_div_dvd_iff_dvd_mul
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_dvd_iff_dvd_mul"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_div_dvd_iff_dvd_mul
  unless ax.isEmpty do throwError "Axioms in Int.div_dvd_iff_dvd_mul: {ax}"
  logInfo "exact zero-axiom: Int.div_dvd_iff_dvd_mul"
