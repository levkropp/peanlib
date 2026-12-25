import IntDivGraph
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Int.Even
import ParityReplay_b8af3e86c00a9ca6
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem parity_auto_int_two_dvd_mul_add_one (x:Int) : (2:Int) ∣ x*(x+1) := by
  exact (dvdBridge (natCode 2) (rawMul (encode x) (rawAdd (encode x) (natCode 1))) (natCode_correct 2)
    (mul_correct _ _ (decode_encode x) (add_correct _ _ (decode_encode x) (natCode_correct 1)))).mp
    (Replay_parity_auto_b8af3e86c00a9ca6.exportedNegative (encode x).pos (encode x).neg)
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.two_dvd_mul_add_one
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_two_dvd_mul_add_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.two_dvd_mul_add_one"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_two_dvd_mul_add_one
  unless ax.isEmpty do throwError "Axioms in Int.two_dvd_mul_add_one: {ax}"
  logInfo "exact zero-axiom: Int.two_dvd_mul_add_one"
