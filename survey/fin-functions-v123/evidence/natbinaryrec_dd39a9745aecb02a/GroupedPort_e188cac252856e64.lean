import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinXorGraph
import NatBinaryRecExact
import NatEvenOddRecExact
import Mathlib.Data.Nat.EvenOddRec
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b72e600c921a : ∀ {P:Nat→Sort u} (h0:P 0) (he:∀ i,P i→P (2*i)) (ho:∀ i,P i→P (2*i+1)), he 0 h0=h0 → ∀ n:Nat, Peanlib.NatEvenOddRecExact.evenOddCF h0 he ho (2*n)=he n (Peanlib.NatEvenOddRecExact.evenOddCF h0 he ho n) := by
  intro P h0 he ho h n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatEvenOddRecExact.evenEq certificate h0 he ho h n

theorem exact_d2d0d41155c5 : ∀ {P:Nat→Sort u} (h0:P 0) (he:∀ i,P i→P (2*i)) (ho:∀ i,P i→P (2*i+1)), he 0 h0=h0 → ∀ n:Nat, Peanlib.NatEvenOddRecExact.evenOddCF h0 he ho (2*n+1)=ho n (Peanlib.NatEvenOddRecExact.evenOddCF h0 he ho n) := by
  intro P h0 he ho h n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatEvenOddRecExact.oddEq certificate h0 he ho h n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b72e600c921a
#print axioms Peanlib.FinFunctionExact.exact_d2d0d41155c5
