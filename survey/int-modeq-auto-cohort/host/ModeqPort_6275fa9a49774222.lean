import IntCongrBridge
import ModeqReplay_6275fa9a49774222
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_dvd_iff (x0:Int) (x1:Int) (x2:Int) : ((Int.ModEq x0 x1 x2) → ((x0 ∣ x1) ↔ (x0 ∣ x2))) := by
  exact (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (stableIffBridge (dvdBridge (encode x0) (encode x1) (decode_encode x0) (decode_encode x1)) (dvdBridge (encode x0) (encode x2) (decode_encode x0) (decode_encode x2)) (stableDvd x0 x1) (stableDvd x0 x2))).mp (Replay_modeq_auto_6275fa9a49774222.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.dvd_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_dvd_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.dvd_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_dvd_iff
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.dvd_iff: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.dvd_iff"
