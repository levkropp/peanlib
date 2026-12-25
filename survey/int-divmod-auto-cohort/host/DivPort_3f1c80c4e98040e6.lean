import IntDivGraph
import DivReplay_3f1c80c4e98040e6
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divorder_auto_int_div_le_iff_of_dvd_of_pos (x0:Int) (x1:Int) (x2:Int) : (((0:Int) < x1) → ((x1 ∣ x0) → (((x0 / x1) ≤ x2) ↔ (x0 ≤ (x1 * x2))))) := by
  intro h0 h1
  exact (stableIffBridge (signedLeBridge (encode (x0 / x1)) (encode x2) (decode_encode (x0 / x1)) (decode_encode x2)) (signedLeBridge (encode x0) (rawMul (encode x1) (encode x2)) (decode_encode x0) (mul_correct (encode x1) (encode x2) (decode_encode x1) (decode_encode x2))) (fun h : ¬¬((x0 / x1) ≤ x2) => Decidable.byContradiction h) (fun h : ¬¬(x0 ≤ (x1 * x2)) => Decidable.byContradiction h)).mp (Replay_divorder_auto_3f1c80c4e98040e6.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x0 / x1)).pos (encode (x0 / x1)).neg ((ltBridge (natCode 0) (encode x1) (natCode_correct 0) (decode_encode x1)).mpr h0) ((eqBridge (encode x0) (rawMul (encode x1) (encode (x0 / x1))) (decode_encode x0) (mul_correct (encode x1) (encode (x0 / x1)) (decode_encode x1) (decode_encode (x0 / x1)))).mpr (edivExact x1 x0 h1)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_le_iff_of_dvd_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_div_le_iff_of_dvd_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_le_iff_of_dvd_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_div_le_iff_of_dvd_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.div_le_iff_of_dvd_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.div_le_iff_of_dvd_of_pos"
