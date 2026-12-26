import ExactDigitTelescopeBase
import Mathlib.Data.Nat.Digits.Lemmas
import Lean
open Peanlib.ScopeListSum
open Lean Elab Command
def sourceRangeSum (p n k :Nat) : Nat := ∑ i ∈ Finset.range k, n/p^(i+1)
def cleanRangeSum (p n k :Nat) : Nat := sumNat ((List.range k).map (fun i=>n/Nat.pow p (i+1)))
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok b := Kernel.isDefEq env {} (mkConst `sourceRangeSum) (mkConst `cleanRangeSum) | throwError "kernel error"
  IO.println b
#print axioms cleanRangeSum
#print axioms Nat.zero_div
