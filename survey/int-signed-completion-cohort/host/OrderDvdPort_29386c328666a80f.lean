import IntDivGraph
import OrderDvdReplay_29386c328666a80f
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem order_dvd_int_le_add_iff_lt_of_dvd_sub (x0:Int) (x1:Int) (x2:Int) : (((0:Int) < x0) → ((x0 ∣ (x2 - x1)) → (((x0 + x1) ≤ x2) ↔ (x1 < x2)))) := by
  intro h0 h1
  exact (stableIffBridge (signedLeBridge (rawAdd (encode x0) (encode x1)) (encode x2) (add_correct (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (decode_encode x2)) (ltBridge (encode x1) (encode x2) (decode_encode x1) (decode_encode x2)) (fun h : ¬¬((x0 + x1) ≤ x2) => Decidable.byContradiction h) (fun h : ¬¬(x1 < x2) => Decidable.byContradiction h)).mp (Replay_order_dvd_29386c328666a80f.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode ((x2 - x1) / x0)).pos (encode ((x2 - x1) / x0)).neg ((ltBridge (natCode 0) (encode x0) (natCode_correct 0) (decode_encode x0)).mpr h0) ((eqBridge (rawAdd (encode x2) (rawNeg (encode x1))) (rawMul (encode x0) (encode ((x2 - x1) / x0))) (add_correct (encode x2) (rawNeg (encode x1)) (decode_encode x2) (neg_correct (encode x1) (decode_encode x1))) (mul_correct (encode x0) (encode ((x2 - x1) / x0)) (decode_encode x0) (decode_encode ((x2 - x1) / x0)))).mpr (edivExact x0 (x2 - x1) h1)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_add_iff_lt_of_dvd_sub
  let t ← getConstInfo ``Peanlib.SignedDiv.order_dvd_int_le_add_iff_lt_of_dvd_sub
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_add_iff_lt_of_dvd_sub"
  let ax ← collectAxioms ``Peanlib.SignedDiv.order_dvd_int_le_add_iff_lt_of_dvd_sub
  unless ax.isEmpty do throwError "Axioms in Int.le_add_iff_lt_of_dvd_sub: {ax}"
  logInfo "exact zero-axiom: Int.le_add_iff_lt_of_dvd_sub"
