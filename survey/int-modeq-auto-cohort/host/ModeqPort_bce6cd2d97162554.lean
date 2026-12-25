import IntCongrBridge
import ModeqReplay_bce6cd2d97162554
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_zero_iff_dvd (x0:Int) (x1:Int) : ((Int.ModEq x0 x1 (0:Int)) ↔ (x0 ∣ x1)) := by
  exact (stableIffBridge (modEqBridge (encode x0) (encode x1) (natCode 0) (decode_encode x0) (decode_encode x1) (natCode_correct 0)) (dvdBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (stableModEq x0 x1 (0:Int)) (stableDvd x0 x1)).mp (Replay_modeq_auto_bce6cd2d97162554.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_zero_iff_dvd
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_zero_iff_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_zero_iff_dvd"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_zero_iff_dvd
  unless ax.isEmpty do throwError "Axioms in Int.modEq_zero_iff_dvd: {ax}"
  logInfo "exact zero-axiom: Int.modEq_zero_iff_dvd"
