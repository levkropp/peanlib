import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ModListScalar
import NatModList
import ListBoolCount
import FinTupleRepeat
import BoolAltCountExact
import Mathlib.Data.Bool.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_37a913d85983 : type_of% @List.count_not_add_count := by
  intro l b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countNotSum certificate l b

theorem exact_f7e8c5ec04d7 : type_of% @List.count_add_count_not := by
  intro l b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countSum certificate l b

theorem exact_8f01727aa496 : type_of% @List.count_false_add_count_true := by
  intro l
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countSum certificate l false

theorem exact_83f371576375 : type_of% @List.count_true_add_count_false := by
  intro l
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countSum certificate l true

theorem exact_330807f614fc : type_of% @List.IsChain.count_not_cons := by
  intro b l h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countNotCons certificate b l h

theorem exact_419bab076754 : type_of% @List.IsChain.count_not_eq_count := by
  intro l h he b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countEqual certificate h he b

theorem exact_205a0cafaa80 : type_of% @List.IsChain.count_false_eq_count_true := by
  intro l h he
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countEqual certificate h he true

theorem exact_39a47a1e030f : type_of% @List.IsChain.count_not_le_count_add_one := by
  intro l h b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countBound certificate h b

theorem exact_a56ab3b707ba : type_of% @List.IsChain.count_false_le_count_true_add_one := by
  intro l h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countBound certificate h true

theorem exact_3a916b9b4749 : type_of% @List.IsChain.count_true_le_count_false_add_one := by
  intro l h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.countBound certificate h false

theorem exact_9b5edeb8d534 : type_of% @List.IsChain.two_mul_count_bool_of_even := by
  intro l h he b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.twoEven certificate h he b

theorem exact_202e39227c96 : ∀ {l:List Bool}, List.IsChain (fun x y=>x≠y) l → ∀ b:Bool, 2*l.count b=Peanlib.BoolAltCountExact.parityIte l b := by
  intro l h b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.twoIte certificate h b

theorem exact_9ed640946a39 : type_of% @List.IsChain.length_sub_one_le_two_mul_count_bool := by
  intro l h b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.lowerCount certificate h b

theorem exact_ec765e11a7c1 : type_of% @List.IsChain.length_div_two_le_count_bool := by
  intro l h b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.divisionCount certificate h b

theorem exact_7c40ec9f868c : type_of% @List.IsChain.two_mul_count_bool_le_length_add_one := by
  intro l h b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolAltCountExact.upperCount certificate h b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_37a913d85983
#print axioms Peanlib.FinFunctionExact.exact_f7e8c5ec04d7
#print axioms Peanlib.FinFunctionExact.exact_8f01727aa496
#print axioms Peanlib.FinFunctionExact.exact_83f371576375
#print axioms Peanlib.FinFunctionExact.exact_330807f614fc
#print axioms Peanlib.FinFunctionExact.exact_419bab076754
#print axioms Peanlib.FinFunctionExact.exact_205a0cafaa80
#print axioms Peanlib.FinFunctionExact.exact_39a47a1e030f
#print axioms Peanlib.FinFunctionExact.exact_a56ab3b707ba
#print axioms Peanlib.FinFunctionExact.exact_3a916b9b4749
#print axioms Peanlib.FinFunctionExact.exact_9b5edeb8d534
#print axioms Peanlib.FinFunctionExact.exact_202e39227c96
#print axioms Peanlib.FinFunctionExact.exact_9ed640946a39
#print axioms Peanlib.FinFunctionExact.exact_ec765e11a7c1
#print axioms Peanlib.FinFunctionExact.exact_7c40ec9f868c
