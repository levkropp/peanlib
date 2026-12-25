import IntDivGraph
import DivPolyReplay_9d5b88c4d7dc16f9
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem divpoly_auto_int_mod_modeq (x0:Int) (x1:Int) : (Int.ModEq x1 (x0 % x1) x0) := by

  exact (modEqBridge (encode x1) (encode (x0 % x1)) (encode x0) (decode_encode x1) (decode_encode (x0 % x1)) (decode_encode x0)).mp (Replay_divpoly_auto_9d5b88c4d7dc16f9.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode (x0 / x1)).pos (encode (x0 / x1)).neg (encode (x0 % x1)).pos (encode (x0 % x1)).neg ((eqBridge (encode x0) (rawAdd (encode (x0 % x1)) (rawMul (encode x1) (encode (x0 / x1)))) (decode_encode x0) (add_correct (encode (x0 % x1)) (rawMul (encode x1) (encode (x0 / x1))) (decode_encode (x0 % x1)) (mul_correct (encode x1) (encode (x0 / x1)) (decode_encode x1) (decode_encode (x0 / x1))))).mpr (edivDecompose x0 x1)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mod_modEq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mod_modeq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mod_modEq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mod_modeq
  unless ax.isEmpty do throwError "Axioms in Int.mod_modEq: {ax}"
  logInfo "exact zero-axiom: Int.mod_modEq"
