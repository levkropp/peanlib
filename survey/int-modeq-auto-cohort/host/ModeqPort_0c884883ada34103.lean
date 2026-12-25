import IntCongrBridge
import ModeqReplay_0c884883ada34103
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_iff_dvd (x0:Int) (x1:Int) (x2:Int) : ((Int.ModEq x0 x1 x2) ↔ (x0 ∣ (x2 - x1))) := by
  exact (stableIffBridge (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (dvdBridge (encode x0) (rawAdd (encode x2) (rawNeg (encode x1))) (decode_encode x0) (add_correct (encode x2) (rawNeg (encode x1)) (decode_encode x2) (neg_correct (encode x1) (decode_encode x1)))) (stableModEq x0 x1 x2) (stableDvd x0 (x2 - x1))).mp (Replay_modeq_auto_0c884883ada34103.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_iff_dvd
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_iff_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_iff_dvd"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_iff_dvd
  unless ax.isEmpty do throwError "Axioms in Int.modEq_iff_dvd: {ax}"
  logInfo "exact zero-axiom: Int.modEq_iff_dvd"
