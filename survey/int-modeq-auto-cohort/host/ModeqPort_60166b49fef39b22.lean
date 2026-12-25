import IntCongrBridge
import ModeqReplay_60166b49fef39b22
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_one (x0:Int) (x1:Int) : (Int.ModEq (1:Int) x0 x1) := by
  exact (modEqBridge (natCode 1) (encode x0) (encode x1) (natCode_correct 1) (decode_encode x0) (decode_encode x1)).mp (Replay_modeq_auto_60166b49fef39b22.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_one
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_one"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_one
  unless ax.isEmpty do throwError "Axioms in Int.modEq_one: {ax}"
  logInfo "exact zero-axiom: Int.modEq_one"
