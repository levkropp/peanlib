import IntCongrBridge
import ModeqReplay_49526be091dce065
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_dvd_dvd_zero_modeq_int (x0:Int) (x1:Int) : ((x0 ∣ x1) → (Int.ModEq x0 (0:Int) x1)) := by
  exact (congrImp (dvdBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (modEqBridge (encode x0) (natCode 0) (encode x1) (decode_encode x0) (natCode_correct 0) (decode_encode x1))).mp (Replay_modeq_auto_49526be091dce065.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Dvd.dvd.zero_modEq_int
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_zero_modeq_int
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Dvd.dvd.zero_modEq_int"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_zero_modeq_int
  unless ax.isEmpty do throwError "Axioms in Dvd.dvd.zero_modEq_int: {ax}"
  logInfo "exact zero-axiom: Dvd.dvd.zero_modEq_int"
