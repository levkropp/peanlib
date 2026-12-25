import IntDivGraph
import OrderDvdReplay_4198bd1ff13f26bf
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem order_dvd_int_le_iff_pos_of_dvd (x0:Int) (x1:Int) : (((0:Int) < x0) → ((x0 ∣ x1) → ((x0 ≤ x1) ↔ ((0:Int) < x1)))) := by
  intro h0 h1
  exact (stableIffBridge (signedLeBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (ltBridge (natCode 0) (encode x1) (natCode_correct 0) (decode_encode x1)) (fun h : ¬¬(x0 ≤ x1) => Decidable.byContradiction h) (fun h : ¬¬((0:Int) < x1) => Decidable.byContradiction h)).mp (Replay_order_dvd_4198bd1ff13f26bf.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode (x1 / x0)).pos (encode (x1 / x0)).neg ((ltBridge (natCode 0) (encode x0) (natCode_correct 0) (decode_encode x0)).mpr h0) ((eqBridge (encode x1) (rawMul (encode x0) (encode (x1 / x0))) (decode_encode x1) (mul_correct (encode x0) (encode (x1 / x0)) (decode_encode x0) (decode_encode (x1 / x0)))).mpr (edivExact x0 x1 h1)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_iff_pos_of_dvd
  let t ← getConstInfo ``Peanlib.SignedDiv.order_dvd_int_le_iff_pos_of_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_iff_pos_of_dvd"
  let ax ← collectAxioms ``Peanlib.SignedDiv.order_dvd_int_le_iff_pos_of_dvd
  unless ax.isEmpty do throwError "Axioms in Int.le_iff_pos_of_dvd: {ax}"
  logInfo "exact zero-axiom: Int.le_iff_pos_of_dvd"
