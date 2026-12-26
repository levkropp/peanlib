import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinXorGraph
import FinXorExact
import Mathlib.Data.Fin.Init
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7d1c9cc17f39 : ∀ {n k:Nat}, k=Nat.pow 2 n → ∀ (a b c:Fin k), Peanlib.FinXorExact.finXorCF (Peanlib.FinXorExact.finXorCF a b) c=Peanlib.FinXorExact.finXorCF a (Peanlib.FinXorExact.finXorCF b c) := by
  intro n k h a b c
  have certificate := Replay.exportedNegative
  exact Peanlib.FinXorExact.finAssoc certificate h a b c

theorem exact_8d5fdd911507 : ∀ {k:Nat} (a b:Fin k), Peanlib.FinXorExact.finXorCF a b=Peanlib.FinXorExact.finXorCF b a := by
  intro k a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinXorExact.finComm certificate a b

theorem exact_79d6bec2c4fc : ∀ {k:Nat} [Peanlib.FinXorExact.CleanNZ k] (a:Fin k), Peanlib.FinXorExact.finXorCF a a=Peanlib.FinXorExact.zeroCF := by
  intro k inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.FinXorExact.finSelf certificate a

theorem exact_1293270968ab : ∀ {k:Nat} [Peanlib.FinXorExact.CleanNZ k] (a:Fin k), Peanlib.FinXorExact.finXorCF a Peanlib.FinXorExact.zeroCF=a := by
  intro k inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.FinXorExact.finZero certificate a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7d1c9cc17f39
#print axioms Peanlib.FinFunctionExact.exact_8d5fdd911507
#print axioms Peanlib.FinFunctionExact.exact_79d6bec2c4fc
#print axioms Peanlib.FinFunctionExact.exact_1293270968ab
