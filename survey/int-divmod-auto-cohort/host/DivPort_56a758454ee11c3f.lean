import IntDivGraph
import DivReplay_56a758454ee11c3f
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divorder_auto_int_le_div_iff_of_dvd_of_neg (x0:Int) (x1:Int) (x2:Int) : ((x2 < (0:Int)) → ((x2 ∣ x1) → ((x0 ≤ (x1 / x2)) ↔ (x1 ≤ (x2 * x0))))) := by
  intro h0 h1
  exact (stableIffBridge (signedLeBridge (encode x0) (encode (x1 / x2)) (decode_encode x0) (decode_encode (x1 / x2))) (signedLeBridge (encode x1) (rawMul (encode x2) (encode x0)) (decode_encode x1) (mul_correct (encode x2) (encode x0) (decode_encode x2) (decode_encode x0))) (fun h : ¬¬(x0 ≤ (x1 / x2)) => Decidable.byContradiction h) (fun h : ¬¬(x1 ≤ (x2 * x0)) => Decidable.byContradiction h)).mp (Replay_divorder_auto_56a758454ee11c3f.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x1 / x2)).pos (encode (x1 / x2)).neg ((ltBridge (encode x2) (natCode 0) (decode_encode x2) (natCode_correct 0)).mpr h0) ((eqBridge (encode x1) (rawMul (encode x2) (encode (x1 / x2))) (decode_encode x1) (mul_correct (encode x2) (encode (x1 / x2)) (decode_encode x2) (decode_encode (x1 / x2)))).mpr (edivExact x2 x1 h1)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_div_iff_of_dvd_of_neg
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_le_div_iff_of_dvd_of_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_div_iff_of_dvd_of_neg"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_le_div_iff_of_dvd_of_neg
  unless ax.isEmpty do throwError "Axioms in Int.le_div_iff_of_dvd_of_neg: {ax}"
  logInfo "exact zero-axiom: Int.le_div_iff_of_dvd_of_neg"
