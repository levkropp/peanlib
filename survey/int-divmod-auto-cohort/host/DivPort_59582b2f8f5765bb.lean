import IntDivGraph
import DivReplay_59582b2f8f5765bb
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divorder_auto_int_div_le_div_iff_of_dvd_of_neg_of_neg (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((x1 < (0:Int)) → ((x3 < (0:Int)) → ((x1 ∣ x0) → ((x3 ∣ x2) → (((x0 / x1) ≤ (x2 / x3)) ↔ ((x3 * x0) ≤ (x2 * x1))))))) := by
  intro h0 h1 h2 h3
  exact (stableIffBridge (signedLeBridge (encode (x0 / x1)) (encode (x2 / x3)) (decode_encode (x0 / x1)) (decode_encode (x2 / x3))) (signedLeBridge (rawMul (encode x3) (encode x0)) (rawMul (encode x2) (encode x1)) (mul_correct (encode x3) (encode x0) (decode_encode x3) (decode_encode x0)) (mul_correct (encode x2) (encode x1) (decode_encode x2) (decode_encode x1))) (fun h : ¬¬((x0 / x1) ≤ (x2 / x3)) => Decidable.byContradiction h) (fun h : ¬¬((x3 * x0) ≤ (x2 * x1)) => Decidable.byContradiction h)).mp (Replay_divorder_auto_59582b2f8f5765bb.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode (x0 / x1)).pos (encode (x0 / x1)).neg (encode (x2 / x3)).pos (encode (x2 / x3)).neg ((ltBridge (encode x1) (natCode 0) (decode_encode x1) (natCode_correct 0)).mpr h0) ((ltBridge (encode x3) (natCode 0) (decode_encode x3) (natCode_correct 0)).mpr h1) ((eqBridge (encode x0) (rawMul (encode x1) (encode (x0 / x1))) (decode_encode x0) (mul_correct (encode x1) (encode (x0 / x1)) (decode_encode x1) (decode_encode (x0 / x1)))).mpr (edivExact x1 x0 h2)) ((eqBridge (encode x2) (rawMul (encode x3) (encode (x2 / x3))) (decode_encode x2) (mul_correct (encode x3) (encode (x2 / x3)) (decode_encode x3) (decode_encode (x2 / x3)))).mpr (edivExact x3 x2 h3)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_le_div_iff_of_dvd_of_neg_of_neg
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_div_le_div_iff_of_dvd_of_neg_of_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_le_div_iff_of_dvd_of_neg_of_neg"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_div_le_div_iff_of_dvd_of_neg_of_neg
  unless ax.isEmpty do throwError "Axioms in Int.div_le_div_iff_of_dvd_of_neg_of_neg: {ax}"
  logInfo "exact zero-axiom: Int.div_le_div_iff_of_dvd_of_neg_of_neg"
