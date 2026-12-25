import IntCongrBridge
import ModeqReplay_0a5d98b01d0aa39c
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_zero_iff (x0:Int) (x1:Int) : ((Int.ModEq (0:Int) x0 x1) ↔ (x0 = x1)) := by
  exact (stableIffBridge (modEqBridge (natCode 0) (encode x0) (encode x1) (natCode_correct 0) (decode_encode x0) (decode_encode x1)) (eqBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (stableModEq (0:Int) x0 x1) (fun h : ¬¬(x0 = x1) => Decidable.byContradiction h)).mp (Replay_modeq_auto_0a5d98b01d0aa39c.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_zero_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_zero_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_zero_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_zero_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_zero_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_zero_iff"
