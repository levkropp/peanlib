import Replay
import FinTableBase
import FinTableSupport
import NatLeRecExact
import Mathlib.Data.Nat.Init
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_127a91964d4c : type_of% @Nat.leRec_self := by
  intro n motive refl step
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recSelf certificate refl step

theorem exact_c03adc821fc1 : type_of% @Nat.leRec_succ := by
  intro m n motive refl step h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recSucc certificate refl step h1

theorem exact_a0fd60890619 : type_of% @Nat.leRec_succ' := by
  intro n motive refl step
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recSuccOne certificate refl step

theorem exact_85c6e2d31cd2 : type_of% @Nat.leRec_trans := by
  intro n m k motive refl step hnm hmk
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recTrans certificate refl step hnm hmk

theorem exact_f765cc5965b9 : type_of% @Nat.leRec_succ_left := by
  intro n motive refl step m h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recSuccLeft certificate refl step h1 h2

theorem exact_af06f11a3c2f : type_of% @Nat.leRecOn_self := by
  intro C n next x
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recOnSelf certificate (next:=@next) x

theorem exact_32ada5dd7d83 : type_of% @Nat.leRecOn_succ := by
  intro C n m h1 h2 next x
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recOnSucc certificate h1 (next:=@next) x

theorem exact_04ce755bf465 : type_of% @Nat.leRecOn_succ' := by
  intro C n h next x
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recOnSuccOne certificate (h:=h) (next:=@next) x

theorem exact_79afe35a4053 : type_of% @Nat.leRecOn_trans := by
  intro C n m k hnm hmk next x
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recOnTrans certificate hnm hmk (next:=@next) x

theorem exact_6ff047fdcb49 : type_of% @Nat.leRecOn_succ_left := by
  intro C n m next x h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.recOnSuccLeft certificate (next:=@next) x h1 h2

theorem exact_622f3cecd0aa : type_of% @Nat.decreasingInduction_self := by
  intro n motive of_succ self
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.decSelf certificate of_succ self

theorem exact_ecd09fb211fc : type_of% @Nat.decreasingInduction_succ := by
  intro m n motive of_succ self mn msn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.decSucc certificate of_succ self mn msn

theorem exact_9b981a47152f : type_of% @Nat.decreasingInduction_succ' := by
  intro n motive of_succ self
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.decSuccOne certificate of_succ self

theorem exact_137fc965b776 : type_of% @Nat.decreasingInduction_trans := by
  intro m n k motive hmn hnk of_succ self
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.decTrans certificate hmn hnk of_succ self

theorem exact_56a75b1f398b : type_of% @Nat.decreasingInduction_succ_left := by
  intro m n motive of_succ self smn mn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecExact.decSuccLeft certificate of_succ self smn mn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_127a91964d4c
#print axioms Peanlib.FinFunctionExact.exact_c03adc821fc1
#print axioms Peanlib.FinFunctionExact.exact_a0fd60890619
#print axioms Peanlib.FinFunctionExact.exact_85c6e2d31cd2
#print axioms Peanlib.FinFunctionExact.exact_f765cc5965b9
#print axioms Peanlib.FinFunctionExact.exact_af06f11a3c2f
#print axioms Peanlib.FinFunctionExact.exact_32ada5dd7d83
#print axioms Peanlib.FinFunctionExact.exact_04ce755bf465
#print axioms Peanlib.FinFunctionExact.exact_79afe35a4053
#print axioms Peanlib.FinFunctionExact.exact_6ff047fdcb49
#print axioms Peanlib.FinFunctionExact.exact_622f3cecd0aa
#print axioms Peanlib.FinFunctionExact.exact_ecd09fb211fc
#print axioms Peanlib.FinFunctionExact.exact_9b981a47152f
#print axioms Peanlib.FinFunctionExact.exact_137fc965b776
#print axioms Peanlib.FinFunctionExact.exact_56a75b1f398b
