import IntCongrBridge
import ModeqReplay_5ad66543378bdf67
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_dvd_dvd_modeq_zero_int (x0:Int) (x1:Int) : ((x0 ∣ x1) → (Int.ModEq x0 x1 (0:Int))) := by
  exact (congrImp (dvdBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (modEqBridge (encode x0) (encode x1) (natCode 0) (decode_encode x0) (decode_encode x1) (natCode_correct 0))).mp (Replay_modeq_auto_5ad66543378bdf67.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Dvd.dvd.modEq_zero_int
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_modeq_zero_int
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Dvd.dvd.modEq_zero_int"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_modeq_zero_int
  unless ax.isEmpty do throwError "Axioms in Dvd.dvd.modEq_zero_int: {ax}"
  logInfo "exact zero-axiom: Dvd.dvd.modEq_zero_int"
