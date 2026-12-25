import IntCongrBridge
import ModeqReplay_36665d78e28c5722
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modulus_modeq_zero (x0:Int) : (Int.ModEq x0 x0 (0:Int)) := by
  exact (modEqBridge (encode x0) (encode x0) (natCode 0) (decode_encode x0) (decode_encode x0) (natCode_correct 0)).mp (Replay_modeq_auto_36665d78e28c5722.exportedNegative (encode x0).pos (encode x0).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modulus_modEq_zero
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modulus_modeq_zero
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modulus_modEq_zero"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modulus_modeq_zero
  unless ax.isEmpty do throwError "Axioms in Int.modulus_modEq_zero: {ax}"
  logInfo "exact zero-axiom: Int.modulus_modEq_zero"
