import IntDivGraph
import OrderDvdReplay_800614a03421d0da
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem order_dvd_int_eq_zero_of_dvd_of_nonneg_of_lt (x0:Int) (x1:Int) : (((0:Int) ≤ x0) → ((x0 < x1) → ((x1 ∣ x0) → (x0 = (0:Int))))) := by
  intro h0 h1 h2
  exact (eqBridge (encode x0) (natCode 0) (decode_encode x0) (natCode_correct 0)).mp (Replay_order_dvd_800614a03421d0da.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode (x0 / x1)).pos (encode (x0 / x1)).neg ((signedLeBridge (natCode 0) (encode x0) (natCode_correct 0) (decode_encode x0)).mpr h0) ((ltBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)).mpr h1) ((eqBridge (encode x0) (rawMul (encode x1) (encode (x0 / x1))) (decode_encode x0) (mul_correct (encode x1) (encode (x0 / x1)) (decode_encode x1) (decode_encode (x0 / x1)))).mpr (edivExact x1 x0 h2)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_zero_of_dvd_of_nonneg_of_lt
  let t ← getConstInfo ``Peanlib.SignedDiv.order_dvd_int_eq_zero_of_dvd_of_nonneg_of_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.eq_zero_of_dvd_of_nonneg_of_lt"
  let ax ← collectAxioms ``Peanlib.SignedDiv.order_dvd_int_eq_zero_of_dvd_of_nonneg_of_lt
  unless ax.isEmpty do throwError "Axioms in Int.eq_zero_of_dvd_of_nonneg_of_lt: {ax}"
  logInfo "exact zero-axiom: Int.eq_zero_of_dvd_of_nonneg_of_lt"
