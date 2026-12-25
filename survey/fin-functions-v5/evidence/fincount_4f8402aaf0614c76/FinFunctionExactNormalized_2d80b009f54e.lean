import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2d80b009f54e : ∀ {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p], Peanlib.FinCountClean.count p=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0)+Peanlib.FinCountClean.count (fun i:Fin n=>p i.succ) := by
  intro n p inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCountClean.succCountPrime certificate p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2d80b009f54e
