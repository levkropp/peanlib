import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import FinTupleAntiExact
import FinTupleAntiSmall
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d53946518cf4 : ∀ n:Nat, Peanlib.FinTupleAntiExact.antiCF 1 n=[Peanlib.FinTupleAntiSmall.oneTuple n] := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiSmall.antiOne certificate n

theorem exact_e1cf9f330b72 : ∀ n:Nat, Peanlib.FinTupleAntiExact.antiCF 2 n=(List.Nat.antidiagonal n).map Peanlib.FinTupleAntiSmall.twoTuple := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiSmall.antiTwo certificate n

theorem exact_d37abd027c5f : ∀ n:Nat, ((Peanlib.FinTupleAntiExact.antiCF 1 n):Multiset (Fin 1→Nat))=([Peanlib.FinTupleAntiSmall.oneTuple n]:List (Fin 1→Nat)) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiSmall.antiOneMulti certificate n

theorem exact_9145d06e5e2e : ∀ n:Nat, ((Peanlib.FinTupleAntiExact.antiCF 2 n):Multiset (Fin 2→Nat))=((List.Nat.antidiagonal n).map Peanlib.FinTupleAntiSmall.twoTuple:List (Fin 2→Nat)) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleAntiSmall.antiTwoMulti certificate n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d53946518cf4
#print axioms Peanlib.FinFunctionExact.exact_e1cf9f330b72
#print axioms Peanlib.FinFunctionExact.exact_d37abd027c5f
#print axioms Peanlib.FinFunctionExact.exact_9145d06e5e2e
