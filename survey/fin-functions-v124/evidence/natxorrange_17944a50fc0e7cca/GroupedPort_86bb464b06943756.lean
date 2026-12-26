import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import FinXorGraph
import FinXorExact
import NatXorRangeExact
import Mathlib.Data.Nat.Bitwise
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_86bb464b0694 : ∀ n:Nat, List.foldl Peanlib.FinXorExact.cleanXor 0 (List.range (n+1))=Peanlib.NatXorRangeExact.expectedCF n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatXorRangeExact.xorRange certificate n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_86bb464b0694
