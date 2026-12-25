import IntCongrBridge
import ModeqReplay_ddc346eb14c2bcec
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_modulus_add_iff (x0:Int) (x1:Int) (x2:Int) : ((Int.ModEq x0 x1 (x0 + x2)) ↔ (Int.ModEq x0 x1 x2)) := by
  exact (stableIffBridge (modEqBridge (encode x0) (encode x1) (rawAdd (encode x0) (encode x2)) (decode_encode x0) (decode_encode x1) (add_correct (encode x0) (encode x2) (decode_encode x0) (decode_encode x2))) (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (stableModEq x0 x1 (x0 + x2)) (stableModEq x0 x1 x2)).mp (Replay_modeq_auto_ddc346eb14c2bcec.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_modulus_add_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_modulus_add_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_modulus_add_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_modulus_add_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_modulus_add_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_modulus_add_iff"
