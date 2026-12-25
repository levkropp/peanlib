import IntBitExtSupport
import Mathlib.Data.Int.Lemmas
import ParityReplay_b08834f2b77d044a
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBits
theorem sbitext_auto_int_testbit_lnot : ∀ (n:Int) (k:Nat), itest (Int.lnot n) k=Bool.not (itest n k) := by
  exact signedTestBitLnotArithmeticCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.SignedBits

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.testBit_lnot
  let t ← getConstInfo ``Peanlib.SignedBits.sbitext_auto_int_testbit_lnot
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.testBit_lnot"
  let ax ← collectAxioms ``Peanlib.SignedBits.sbitext_auto_int_testbit_lnot
  unless ax.isEmpty do throwError "Axioms in Int.testBit_lnot: {ax}"
  logInfo "exact zero-axiom: Int.testBit_lnot"
