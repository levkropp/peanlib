import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import NatRangeSubperm
import ReplicateExact
import RevzipExact
import TakeBoundaryExact
import ListLengthExact
import LastBoundaryExact
import InitsTailsExact
import InitsTailsRelations
import PrefixExact
import SliceSublistExact
import ChainSliceExact
import Mathlib.Data.List.Chain
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f6caa25397c1 : type_of% @List.IsChain.take := by
  intro α R l h n
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.takeProof certificate R l h n

theorem exact_028fb912e9f4 : type_of% @List.IsChain.drop := by
  intro α R l h n
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.dropProof certificate R l h n

theorem exact_c3666d621da6 : type_of% @List.IsChain.dropLast := by
  intro α R l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.dropLastProof certificate R l h

theorem exact_5a7b74e9233f : type_of% @List.IsChain.prefix := by
  intro α R l r h hr
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.prefixProof certificate R r l h hr

theorem exact_7dc4b76834e0 : type_of% @List.IsChain.suffix := by
  intro α R l r h hr
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.suffixProof certificate R r l h hr

theorem exact_c6114ca2a642 : type_of% @List.IsChain.infix := by
  intro α R l r h hr
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.infixProof certificate R r l h hr

theorem exact_43ee150cf50b : type_of% @List.isChain_append := by
  intro α R l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.appendIff certificate R l r

theorem exact_7b60b8f89c29 : type_of% @List.IsChain.append := by
  intro α R l r hl hr hh
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.appendComplete certificate R l r hl hr hh

theorem exact_893776bb88fa : type_of% @List.IsChain.left_of_append := by
  intro α R l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.appendLeft certificate R l r h

theorem exact_6a48bb35d382 : type_of% @List.IsChain.right_of_append := by
  intro α R l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.appendRight certificate R l r h

theorem exact_291bd89a6da5 : type_of% @List.IsChain.rel_getLast_head_of_append := by
  intro α R l r h hl hr
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.appendBoundary certificate R l r h hl hr

theorem exact_faf0342ddd85 : type_of% @List.isChain_split := by
  intro α R a l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.splitCons certificate R l r a

theorem exact_8889ab9a1334 : type_of% @List.isChain_cons_split := by
  intro α R a b l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.splitConsHead certificate R l r a b

theorem exact_e9b96269b16e : type_of% @List.isChain_append_cons_cons := by
  intro α R a b l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.splitDouble certificate R l r a b

theorem exact_4622b1cfda70 : type_of% @List.isChain_cons_append_cons_cons := by
  intro α R a b d l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainSliceExact.splitDoubleHead certificate R l r a b d
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f6caa25397c1
#print axioms Peanlib.FinFunctionExact.exact_028fb912e9f4
#print axioms Peanlib.FinFunctionExact.exact_c3666d621da6
#print axioms Peanlib.FinFunctionExact.exact_5a7b74e9233f
#print axioms Peanlib.FinFunctionExact.exact_7dc4b76834e0
#print axioms Peanlib.FinFunctionExact.exact_c6114ca2a642
#print axioms Peanlib.FinFunctionExact.exact_43ee150cf50b
#print axioms Peanlib.FinFunctionExact.exact_7b60b8f89c29
#print axioms Peanlib.FinFunctionExact.exact_893776bb88fa
#print axioms Peanlib.FinFunctionExact.exact_6a48bb35d382
#print axioms Peanlib.FinFunctionExact.exact_291bd89a6da5
#print axioms Peanlib.FinFunctionExact.exact_faf0342ddd85
#print axioms Peanlib.FinFunctionExact.exact_8889ab9a1334
#print axioms Peanlib.FinFunctionExact.exact_e9b96269b16e
#print axioms Peanlib.FinFunctionExact.exact_4622b1cfda70
