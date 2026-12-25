import IntCongrBridge
import ModeqReplay_5d84a1f3936e0ac4
import Lean.Util.CollectAxioms
namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
theorem modeq_auto_int_modeq_sub_right (x0:Int) (x1:Int) (x2:Int) (x3:Int) : ((Int.ModEq x0 x1 x2) → (Int.ModEq x0 (x1 - x3) (x2 - x3))) := by
  exact (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (modEqBridge (encode x0) (rawAdd (encode x1) (rawNeg (encode x3))) (rawAdd (encode x2) (rawNeg (encode x3))) (decode_encode x0) (add_correct (encode x1) (rawNeg (encode x3)) (decode_encode x1) (neg_correct (encode x3) (decode_encode x3))) (add_correct (encode x2) (rawNeg (encode x3)) (decode_encode x2) (neg_correct (encode x3) (decode_encode x3))))).mp (Replay_modeq_auto_5d84a1f3936e0ac4.exportedNegative (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg)
end Peanlib.SignedCongr

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.sub_right
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_right
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.sub_right"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_right
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.sub_right: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.sub_right"
