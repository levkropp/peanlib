import Replay
import FinTableBase
import FinTableSupport
import NatMinFacAuxExact
import NatPrimeIndExact
import Mathlib.Data.Nat.Factorization.Induction
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a3d1a322cc81 : ∀ {motive:Nat→Prop} (zero:motive 0) (one:motive 1) (step:∀ p a,Peanlib.NatPrimeIndExact.PrimeCF p→motive a→motive (p*a)),∀ n,motive n := by
  intro motive zero one step n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatPrimeIndExact.inductPrime certificate zero one step n

theorem exact_147d8abf5573 : ∀ {motive:Nat→Prop} (zero:motive 0) (one:motive 1) (prime:∀ p,Peanlib.NatPrimeIndExact.PrimeCF p→motive p) (mul:∀ a,2≤a→motive a→∀ b,2≤b→motive b→motive (a*b)) (n:Nat),motive n := by
  intro motive zero one prime mul n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatPrimeIndExact.composite certificate zero one prime mul n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a3d1a322cc81
#print axioms Peanlib.FinFunctionExact.exact_147d8abf5573
