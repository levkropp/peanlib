import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListOptionShape
import OptionReachExact
import Mathlib.Data.List.ReduceOption
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_0af745189284 : type_of% @List.reduceOption_eq_nil_iff := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.nilIff certificate l

theorem exact_6acb6973ceca : type_of% @List.reduceOption_replicate_none := by
  intro α n
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.replicateNone certificate n

theorem exact_c7bbdf5743b3 : type_of% @List.reduceOption_eq_singleton_iff := by
  intro α l a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.singletonIff certificate l a

theorem exact_3fc5caf76c93 : type_of% @List.reduceOption_eq_concat_iff := by
  intro α l p a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.concatIff certificate l p a

theorem exact_e7dd6989ca24 : type_of% @List.reduceOption_mem_iff := by
  intro α l a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.memIff certificate a l

theorem exact_75e6bfb81f51 : ∀ {α:Type u} {l:List (Option α)} {a:α}, (∃ i:Nat, Peanlib.OptionReachExact.readOpt l i=some (some a)) ↔ ∃ i:Nat, Peanlib.OptionReachExact.readOpt l.reduceOption i=some a := by
  intro α l a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionReachExact.getQReachIff certificate a l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_0af745189284
#print axioms Peanlib.FinFunctionExact.exact_6acb6973ceca
#print axioms Peanlib.FinFunctionExact.exact_c7bbdf5743b3
#print axioms Peanlib.FinFunctionExact.exact_3fc5caf76c93
#print axioms Peanlib.FinFunctionExact.exact_e7dd6989ca24
#print axioms Peanlib.FinFunctionExact.exact_75e6bfb81f51
