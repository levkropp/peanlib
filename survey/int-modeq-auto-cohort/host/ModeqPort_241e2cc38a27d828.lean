import IntCongrBridge
import ModeqReplay_241e2cc38a27d828
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_add_fac_self (x0:Int) (x1:Int) (x2:Int) : (Int.ModEq x2 (x0 + (x2 * x1)) x0) := by
  exact (modEqBridge (encode x2) (rawAdd (encode x0) (rawMul (encode x2) (encode x1))) (encode x0) (decode_encode x2) (add_correct (encode x0) (rawMul (encode x2) (encode x1)) (decode_encode x0) (mul_correct (encode x2) (encode x1) (decode_encode x2) (decode_encode x1))) (decode_encode x0)).mp (Replay_modeq_auto_241e2cc38a27d828.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_add_fac_self
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_fac_self
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_add_fac_self"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_fac_self
  unless ax.isEmpty do throwError "Axioms in Int.modEq_add_fac_self: {ax}"
  logInfo "exact zero-axiom: Int.modEq_add_fac_self"
