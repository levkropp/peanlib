import IntCongrBridge
import ModeqReplay_8d9e5ab29d3373e8
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_sub (x0:Int) (x1:Int) : (Int.ModEq (x0 - x1) x0 x1) := by
  exact (modEqBridge (rawAdd (encode x0) (rawNeg (encode x1))) (encode x0) (encode x1) (add_correct (encode x0) (rawNeg (encode x1)) (decode_encode x0) (neg_correct (encode x1) (decode_encode x1))) (decode_encode x0) (decode_encode x1)).mp (Replay_modeq_auto_8d9e5ab29d3373e8.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_sub
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_sub"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub
  unless ax.isEmpty do throwError "Axioms in Int.modEq_sub: {ax}"
  logInfo "exact zero-axiom: Int.modEq_sub"
