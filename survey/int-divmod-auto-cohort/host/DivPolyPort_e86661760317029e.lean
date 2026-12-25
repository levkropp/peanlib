import IntDivGraph
import DivPolyReplay_e86661760317029e
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_modeq_iff_eq_of_div_eq (x0:Int) (x1:Int) (x2:Int) : (((x1 / x0) = (x2 / x0)) → ((Int.ModEq x0 x1 x2) ↔ (x1 = x2))) := by
  intro h0
  exact (stableIffBridge (eqBridge (encode (x1 % x0)) (encode (x2 % x0)) (decode_encode (x1 % x0)) (decode_encode (x2 % x0))) (eqBridge (encode x1) (encode x2) (decode_encode x1) (decode_encode x2)) (fun h : ¬¬((x1 % x0) = (x2 % x0)) => Decidable.byContradiction h) (fun h : ¬¬(x1 = x2) => Decidable.byContradiction h)).mp (Replay_divpoly_auto_e86661760317029e.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode (x1 / x0)).pos (encode (x1 / x0)).neg (encode (x1 % x0)).pos (encode (x1 % x0)).neg (encode (x2 / x0)).pos (encode (x2 / x0)).neg (encode (x2 % x0)).pos (encode (x2 % x0)).neg ((eqBridge (encode x1) (rawAdd (encode (x1 % x0)) (rawMul (encode x0) (encode (x1 / x0)))) (decode_encode x1) (add_correct (encode (x1 % x0)) (rawMul (encode x0) (encode (x1 / x0))) (decode_encode (x1 % x0)) (mul_correct (encode x0) (encode (x1 / x0)) (decode_encode x0) (decode_encode (x1 / x0))))).mpr (edivDecompose x1 x0)) ((eqBridge (encode x2) (rawAdd (encode (x2 % x0)) (rawMul (encode x0) (encode (x2 / x0)))) (decode_encode x2) (add_correct (encode (x2 % x0)) (rawMul (encode x0) (encode (x2 / x0))) (decode_encode (x2 % x0)) (mul_correct (encode x0) (encode (x2 / x0)) (decode_encode x0) (decode_encode (x2 / x0))))).mpr (edivDecompose x2 x0)) ((eqBridge (encode (x1 / x0)) (encode (x2 / x0)) (decode_encode (x1 / x0)) (decode_encode (x2 / x0))).mpr h0))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_iff_eq_of_div_eq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_modeq_iff_eq_of_div_eq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_iff_eq_of_div_eq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_modeq_iff_eq_of_div_eq
  unless ax.isEmpty do throwError "Axioms in Int.modEq_iff_eq_of_div_eq: {ax}"
  logInfo "exact zero-axiom: Int.modEq_iff_eq_of_div_eq"
