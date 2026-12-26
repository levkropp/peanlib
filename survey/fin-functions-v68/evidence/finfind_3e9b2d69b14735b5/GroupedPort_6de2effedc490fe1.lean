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
import ListFirstShape
import TakeWhileExact
import FindWhileExact
import Mathlib.Data.List.TakeWhile
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5e98be9606c9 : type_of% @List.find?_eq_head?_dropWhile_not := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.FindWhileExact.findHead certificate p l

theorem exact_6e5b4b7ca01f : type_of% @List.find?_not_eq_head?_dropWhile := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.FindWhileExact.findNotHead certificate p l

theorem exact_96f49da40958 : ∀ {α:Type u} {p:α→Bool} {l:List α} (h:∃ a∈l,p a),l.find? p=some ((l.dropWhile (fun a=>!p a)).head (Peanlib.FindWhileExact.nonemptyFound Replay.exportedNegative p l h)) := by
  intro α p l h
  have certificate := Replay.exportedNegative
  exact Peanlib.FindWhileExact.findHeadSome certificate p l h

theorem exact_4747474f32e8 : ∀ {α:Type u} {p:α→Bool} {l:List α} (h:∃ a∈l,¬p a),l.find? (fun a=>!p a)=some ((l.dropWhile p).head (Peanlib.FindWhileExact.nonemptyNotFound Replay.exportedNegative p l h)) := by
  intro α p l h
  have certificate := Replay.exportedNegative
  exact Peanlib.FindWhileExact.findNotHeadSome certificate p l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5e98be9606c9
#print axioms Peanlib.FinFunctionExact.exact_6e5b4b7ca01f
#print axioms Peanlib.FinFunctionExact.exact_96f49da40958
#print axioms Peanlib.FinFunctionExact.exact_4747474f32e8
