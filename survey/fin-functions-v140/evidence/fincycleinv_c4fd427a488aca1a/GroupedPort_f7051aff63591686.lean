import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinXorNumGraph
import FinCycleRangeClean
import FinCycleRangeExact
import FinCycleRangeInverse
import FinCycleRangeTuple
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e84e742c1264 : ∀ {n:Nat} {α:Type u} (p:Fin (n+1)) (a:α) (x:Fin n→α) (j:Fin (n+1)), Peanlib.FinTupleInsert.insertCF (α:=fun _=>α) p a x (Peanlib.CycleRangeCF.cycleBackCF p j)=Peanlib.FinTupleCons.consCF (α:=fun _=>α) a x j := by
  intro n α p a x j
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeTuple.insertBack certificate p a x j

theorem exact_94de11f86b65 : ∀ {n:Nat} {α:Type u} (a:α) (x:Fin n→α) (p j:Fin (n+1)), Peanlib.FinTupleCons.consCF (α:=fun _=>α) a x (Peanlib.CycleRangeCF.cycleFwdCF p j)=Peanlib.FinTupleInsert.insertCF (α:=fun _=>α) p a x j := by
  intro n α a x p j
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleRangeTuple.consForward certificate a x p j
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e84e742c1264
#print axioms Peanlib.FinFunctionExact.exact_94de11f86b65
