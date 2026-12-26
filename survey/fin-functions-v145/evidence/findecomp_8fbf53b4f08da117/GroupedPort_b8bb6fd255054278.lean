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
import FinPermDecomposeClean
import FinPermDecomposeExact
import OptionPermDecomposeExact
import Mathlib.GroupTheory.Perm.Option
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b8bb6fd25505 : ∀ {α:Type u} [deq:DecidableEq α] (e:Equiv.Perm α) (x:Option α), Peanlib.OptionPermDecomposeExact.decompCF none e x=Option.map e.toFun x := by
  intro α deq e x
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionPermDecomposeExact.decomposeNone certificate e x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b8bb6fd25505
