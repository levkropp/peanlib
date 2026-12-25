import IntDivGraph
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Int.Even
import ParityReplay_1d921390e94fc229
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem parity_auto_int_two_not_dvd_two_mul_add_one (x:Int) : ¬ ((2:Int) ∣ 2*x+1) := by
  exact (not_congr (dvdBridge (natCode 2) (rawAdd (rawMul (natCode 2) (encode x)) (natCode 1)) (natCode_correct 2)
    (add_correct _ _ (mul_correct _ _ (natCode_correct 2) (decode_encode x)) (natCode_correct 1)))).mp
    (Replay_parity_auto_1d921390e94fc229.exportedNegative (encode x).pos (encode x).neg)
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.two_not_dvd_two_mul_add_one
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_two_not_dvd_two_mul_add_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.two_not_dvd_two_mul_add_one"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_two_not_dvd_two_mul_add_one
  unless ax.isEmpty do throwError "Axioms in Int.two_not_dvd_two_mul_add_one: {ax}"
  logInfo "exact zero-axiom: Int.two_not_dvd_two_mul_add_one"
