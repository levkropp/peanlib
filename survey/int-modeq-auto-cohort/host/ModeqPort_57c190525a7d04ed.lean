import IntCongrBridge
import ModeqReplay_57c190525a7d04ed
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_right_modeq_add_iff (x0:Int) (x1:Int) (x2:Int) : ((Int.ModEq x0 x2 (x1 + x2)) ↔ (x0 ∣ x1)) := by
  exact (stableIffBridge (modEqBridge (encode x0) (encode x2) (rawAdd (encode x1) (encode x2)) (decode_encode x0) (decode_encode x2) (add_correct (encode x1) (encode x2) (decode_encode x1) (decode_encode x2))) (dvdBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (stableModEq x0 x2 (x1 + x2)) (stableDvd x0 x1)).mp (Replay_modeq_auto_57c190525a7d04ed.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.right_modEq_add_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_right_modeq_add_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.right_modEq_add_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_right_modeq_add_iff
  unless ax.isEmpty do throwError "Axioms in Int.right_modEq_add_iff: {ax}"
  logInfo "exact zero-axiom: Int.right_modEq_add_iff"
