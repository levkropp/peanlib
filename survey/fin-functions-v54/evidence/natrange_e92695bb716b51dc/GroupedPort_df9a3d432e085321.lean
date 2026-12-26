import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import RevzipExact
import Mathlib.Data.List.Zip
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4c25fb7b857f : type_of% @List.length_revzip := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.RevzipExact.revzipLen certificate l

theorem exact_c7fce37e1c1f : type_of% @List.unzip_revzip := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.RevzipExact.revzipUnzip certificate l

theorem exact_76754193196f : type_of% @List.revzip_map_fst := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.RevzipExact.revzipFst certificate l

theorem exact_0ab50a49081d : type_of% @List.revzip_map_snd := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.RevzipExact.revzipSnd certificate l

theorem exact_8447ca8ab046 : type_of% @List.reverse_revzip := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.RevzipExact.reverseRevzip certificate l

theorem exact_2d451b261ca0 : type_of% @List.revzip_swap := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.RevzipExact.swapRevzip certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4c25fb7b857f
#print axioms Peanlib.FinFunctionExact.exact_c7fce37e1c1f
#print axioms Peanlib.FinFunctionExact.exact_76754193196f
#print axioms Peanlib.FinFunctionExact.exact_0ab50a49081d
#print axioms Peanlib.FinFunctionExact.exact_8447ca8ab046
#print axioms Peanlib.FinFunctionExact.exact_2d451b261ca0
