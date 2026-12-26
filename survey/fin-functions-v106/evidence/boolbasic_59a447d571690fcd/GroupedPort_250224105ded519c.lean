import Replay
import FinTableBase
import FinTableSupport
import BoolBasicExact
import Mathlib.Data.Bool.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_908391824cf0 : type_of% @Bool.true_eq_false_eq_False := by
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.trueNeFalse certificate

theorem exact_c8254c1ad46b : type_of% @Bool.false_eq_true_eq_False := by
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.falseNeTrue certificate

theorem exact_905ab4a324ae : type_of% @Bool.eq_false_of_not_eq_true := by
  intro b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.falseOfNot certificate b h

theorem exact_1aba56e833b7 : type_of% @Bool.eq_true_of_not_eq_false := by
  intro b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.trueOfNot certificate b h

theorem exact_8285ce161c5e : type_of% @Bool.bool_iff_false := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.falseIff certificate b

theorem exact_5fc6a3b3875e : type_of% @Bool.bool_eq_false := by
  intro b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.falseOfNot certificate b h

theorem exact_251f7aabf0d3 : type_of% @Bool.coe_xor_iff := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.xorProp certificate a b

theorem exact_b8dc123cc761 : type_of% @Bool.dichotomy := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.bitCases certificate b

theorem exact_ec132366c250 : type_of% @Bool.not_ne_id := by
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.notNeId certificate

theorem exact_18f220ae6a61 : type_of% @Bool.or_inl := by
  intro a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.orInL certificate a b h

theorem exact_2339c991b273 : type_of% @Bool.or_inr := by
  intro a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.orInR certificate a b h

theorem exact_bf46a3a00b19 : type_of% @Bool.and_elim_left := by
  intro a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.andElimL certificate a b h

theorem exact_39161a0cbb21 : type_of% @Bool.and_intro := by
  intro a b ha hb
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.andIntro certificate a b ha hb

theorem exact_3b4da8670912 : type_of% @Bool.and_elim_right := by
  intro a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.andElimR certificate a b h

theorem exact_adc9e4842707 : type_of% @Bool.eq_not_iff := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.eqNotIff certificate a b

theorem exact_a14f26e53d27 : type_of% @Bool.not_eq_iff := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.notEqIff certificate a b

theorem exact_7d814a87cf71 : type_of% @Bool.ne_not := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.neNot certificate a b

theorem exact_5b6f48cd1c27 : type_of% @Bool.not_ne_self := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.notNeSelf certificate b

theorem exact_ad421dc26447 : type_of% @Bool.self_ne_not := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.selfNeNot certificate b

theorem exact_3903eb3b0d94 : type_of% @Bool.eq_or_eq_not := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.eqOrEqNot certificate a b

theorem exact_027613ed8245 : type_of% @Bool.not_iff_not := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.notIffNot certificate b

theorem exact_0365a64bfb39 : type_of% @Bool.eq_true_of_not_eq_false' := by
  intro a h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.trueOfNotFalse certificate a h

theorem exact_781f3a43820c : type_of% @Bool.eq_false_of_not_eq_true' := by
  intro a h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.falseOfNotTrue certificate a h

theorem exact_01728b278667 : type_of% @Bool.xor_iff_ne := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.xorIffNe certificate a b

theorem exact_4b3713a8861d : type_of% @Bool.lt_iff := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.ltIff certificate a b

theorem exact_97ba153df19d : type_of% @Bool.false_lt_true := by
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.falseLtTrue certificate

theorem exact_ffe41252d1c4 : type_of% @Bool.le_iff_imp := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.leIff certificate a b

theorem exact_4fc335aaeb0f : type_of% @Bool.and_le_left := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.andLeL certificate a b

theorem exact_678f0508982e : type_of% @Bool.and_le_right := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.andLeR certificate a b

theorem exact_f2ce595fca92 : type_of% @Bool.le_and := by
  intro a b d ha hb
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.leAnd certificate a b d ha hb

theorem exact_a1ffe3fd5268 : type_of% @Bool.left_le_or := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.leftLeOr certificate a b

theorem exact_699760760ab1 : type_of% @Bool.right_le_or := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.rightLeOr certificate a b

theorem exact_c9382ff54d11 : type_of% @Bool.or_le := by
  intro a b d ha hb
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.orLe certificate a b d ha hb

theorem exact_5b9a3497d292 : type_of% @Bool.ofNat_zero := by
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.ofNatZero certificate

theorem exact_d9766f7f424b : type_of% @Bool.ofNat_add_one := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.ofNatSucc certificate n

theorem exact_285740771503 : type_of% @Bool.toNat_beq_zero := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.toNatBeqZero certificate b

theorem exact_6c4ff0fcf89f : type_of% @Bool.toNat_bne_zero := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.toNatBneZero certificate b

theorem exact_b6e6370ebf1f : type_of% @Bool.toNat_beq_one := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.toNatBeqOne certificate b

theorem exact_0e0a3c77506e : type_of% @Bool.toNat_bne_one := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.toNatBneOne certificate b

theorem exact_55b76d840ac5 : type_of% @Bool.ofNat_le_ofNat := by
  intro n m h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.ofNatMono certificate h

theorem exact_b331846a3a61 : type_of% @Bool.toNat_le_toNat := by
  intro a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.toNatMono certificate a b h

theorem exact_35ef166d974d : type_of% @Bool.ofNat_toNat := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.ofNatToNat certificate b

theorem exact_06361dbd0615 : type_of% @Bool.injective_iff := by
  intro α f
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.injectiveIff certificate f

theorem exact_c950b27df86d : type_of% @Bool.apply_apply_apply := by
  intro f x
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolBasicExact.kaminski certificate f x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_908391824cf0
#print axioms Peanlib.FinFunctionExact.exact_c8254c1ad46b
#print axioms Peanlib.FinFunctionExact.exact_905ab4a324ae
#print axioms Peanlib.FinFunctionExact.exact_1aba56e833b7
#print axioms Peanlib.FinFunctionExact.exact_8285ce161c5e
#print axioms Peanlib.FinFunctionExact.exact_5fc6a3b3875e
#print axioms Peanlib.FinFunctionExact.exact_251f7aabf0d3
#print axioms Peanlib.FinFunctionExact.exact_b8dc123cc761
#print axioms Peanlib.FinFunctionExact.exact_ec132366c250
#print axioms Peanlib.FinFunctionExact.exact_18f220ae6a61
#print axioms Peanlib.FinFunctionExact.exact_2339c991b273
#print axioms Peanlib.FinFunctionExact.exact_bf46a3a00b19
#print axioms Peanlib.FinFunctionExact.exact_39161a0cbb21
#print axioms Peanlib.FinFunctionExact.exact_3b4da8670912
#print axioms Peanlib.FinFunctionExact.exact_adc9e4842707
#print axioms Peanlib.FinFunctionExact.exact_a14f26e53d27
#print axioms Peanlib.FinFunctionExact.exact_7d814a87cf71
#print axioms Peanlib.FinFunctionExact.exact_5b6f48cd1c27
#print axioms Peanlib.FinFunctionExact.exact_ad421dc26447
#print axioms Peanlib.FinFunctionExact.exact_3903eb3b0d94
#print axioms Peanlib.FinFunctionExact.exact_027613ed8245
#print axioms Peanlib.FinFunctionExact.exact_0365a64bfb39
#print axioms Peanlib.FinFunctionExact.exact_781f3a43820c
#print axioms Peanlib.FinFunctionExact.exact_01728b278667
#print axioms Peanlib.FinFunctionExact.exact_4b3713a8861d
#print axioms Peanlib.FinFunctionExact.exact_97ba153df19d
#print axioms Peanlib.FinFunctionExact.exact_ffe41252d1c4
#print axioms Peanlib.FinFunctionExact.exact_4fc335aaeb0f
#print axioms Peanlib.FinFunctionExact.exact_678f0508982e
#print axioms Peanlib.FinFunctionExact.exact_f2ce595fca92
#print axioms Peanlib.FinFunctionExact.exact_a1ffe3fd5268
#print axioms Peanlib.FinFunctionExact.exact_699760760ab1
#print axioms Peanlib.FinFunctionExact.exact_c9382ff54d11
#print axioms Peanlib.FinFunctionExact.exact_5b9a3497d292
#print axioms Peanlib.FinFunctionExact.exact_d9766f7f424b
#print axioms Peanlib.FinFunctionExact.exact_285740771503
#print axioms Peanlib.FinFunctionExact.exact_6c4ff0fcf89f
#print axioms Peanlib.FinFunctionExact.exact_b6e6370ebf1f
#print axioms Peanlib.FinFunctionExact.exact_0e0a3c77506e
#print axioms Peanlib.FinFunctionExact.exact_55b76d840ac5
#print axioms Peanlib.FinFunctionExact.exact_b331846a3a61
#print axioms Peanlib.FinFunctionExact.exact_35ef166d974d
#print axioms Peanlib.FinFunctionExact.exact_06361dbd0615
#print axioms Peanlib.FinFunctionExact.exact_c950b27df86d
