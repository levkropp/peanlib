import IntCongrBridge
import ModeqReplay_5bd859b61c016baa
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_add_modeq_right_iff (x0:Int) (x1:Int) (x2:Int) : ((Int.ModEq x0 (x1 + x2) x2) ↔ (x0 ∣ x1)) := by
  exact (stableIffBridge (modEqBridge (encode x0) (rawAdd (encode x1) (encode x2)) (encode x2) (decode_encode x0) (add_correct (encode x1) (encode x2) (decode_encode x1) (decode_encode x2)) (decode_encode x2)) (dvdBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (stableModEq x0 (x1 + x2) x2) (stableDvd x0 x1)).mp (Replay_modeq_auto_5bd859b61c016baa.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.add_modEq_right_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_add_modeq_right_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.add_modEq_right_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_add_modeq_right_iff
  unless ax.isEmpty do throwError "Axioms in Int.add_modEq_right_iff: {ax}"
  logInfo "exact zero-axiom: Int.add_modEq_right_iff"
