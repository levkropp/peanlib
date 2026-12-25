import IntDivGraph
import DivPolyReplay_afc82bb3cc1c34d9
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_modeq_of_div (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((Int.ModEq (x0 / x3) (x1 / x3) (x2 / x3)) → ((x3 ∣ x1) → ((x3 ∣ x2) → ((x3 ∣ x0) → (Int.ModEq x0 x1 x2))))) := by
  intro h0 h1 h2 h3
  exact (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)).mp (Replay_divpoly_auto_afc82bb3cc1c34d9.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode (x0 / x3)).pos (encode (x0 / x3)).neg (encode (x1 / x3)).pos (encode (x1 / x3)).neg (encode (x2 / x3)).pos (encode (x2 / x3)).neg ((eqBridge (encode x0) (rawMul (encode x3) (encode (x0 / x3))) (decode_encode x0) (mul_correct (encode x3) (encode (x0 / x3)) (decode_encode x3) (decode_encode (x0 / x3)))).mpr (edivExact x3 x0 h3)) ((eqBridge (encode x1) (rawMul (encode x3) (encode (x1 / x3))) (decode_encode x1) (mul_correct (encode x3) (encode (x1 / x3)) (decode_encode x3) (decode_encode (x1 / x3)))).mpr (edivExact x3 x1 h1)) ((eqBridge (encode x2) (rawMul (encode x3) (encode (x2 / x3))) (decode_encode x2) (mul_correct (encode x3) (encode (x2 / x3)) (decode_encode x3) (decode_encode (x2 / x3)))).mpr (edivExact x3 x2 h2)) ((modEqBridge (encode (x0 / x3)) (encode (x1 / x3)) (encode (x2 / x3)) (decode_encode (x0 / x3)) (decode_encode (x1 / x3)) (decode_encode (x2 / x3))).mpr h0))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.of_div
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_modeq_of_div
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.of_div"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_modeq_of_div
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.of_div: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.of_div"
