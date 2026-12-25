import IntDivGraph
import DivPolyReplay_eefb2060bb85a210
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_ext_ediv_modeq (x0:Int) (x1:Int) (x2:Int) : (((x1 / x0) = (x2 / x0)) → ((Int.ModEq x0 x1 x2) → (x1 = x2))) := by
  intro h0 h1
  exact (eqBridge (encode x1) (encode x2) (decode_encode x1) (decode_encode x2)).mp (Replay_divpoly_auto_eefb2060bb85a210.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x1 / x0)).pos (encode (x1 / x0)).neg (encode (x1 % x0)).pos (encode (x1 % x0)).neg (encode (x2 / x0)).pos (encode (x2 / x0)).neg (encode (x2 % x0)).pos (encode (x2 % x0)).neg ((eqBridge (encode x1) (rawAdd (encode (x1 % x0)) (rawMul (encode x0) (encode (x1 / x0)))) (decode_encode x1) (add_correct (encode (x1 % x0)) (rawMul (encode x0) (encode (x1 / x0))) (decode_encode (x1 % x0)) (mul_correct (encode x0) (encode (x1 / x0)) (decode_encode x0) (decode_encode (x1 / x0))))).mpr (edivDecompose x1 x0)) ((eqBridge (encode x2) (rawAdd (encode (x2 % x0)) (rawMul (encode x0) (encode (x2 / x0)))) (decode_encode x2) (add_correct (encode (x2 % x0)) (rawMul (encode x0) (encode (x2 / x0))) (decode_encode (x2 % x0)) (mul_correct (encode x0) (encode (x2 / x0)) (decode_encode x0) (decode_encode (x2 / x0))))).mpr (edivDecompose x2 x0)) ((eqBridge (encode (x1 / x0)) (encode (x2 / x0)) (decode_encode (x1 / x0)) (decode_encode (x2 / x0))).mpr h0) ((eqBridge (encode (x1 % x0)) (encode (x2 % x0)) (decode_encode (x1 % x0)) (decode_encode (x2 % x0))).mpr h1))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ext_ediv_modEq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_ext_ediv_modeq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ext_ediv_modEq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_ext_ediv_modeq
  unless ax.isEmpty do throwError "Axioms in Int.ext_ediv_modEq: {ax}"
  logInfo "exact zero-axiom: Int.ext_ediv_modEq"
