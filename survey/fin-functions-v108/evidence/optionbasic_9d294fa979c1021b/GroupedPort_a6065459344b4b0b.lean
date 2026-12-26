import Replay
import FinTableBase
import FinTableSupport
import OptionBasicExact
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.Defs
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_670dbf807100 : type_of% @Option.mem_map := by
  intro α β f y o
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.mapMem certificate f o y

theorem exact_7c4cfea77729 : type_of% @Option.mem_map_of_injective := by
  intro α β f H a o
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.mapMemInj certificate f H a o

theorem exact_b33ccfa1efe7 : type_of% @Option.forall_mem_map := by
  intro α β f o p
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.forallMemMap certificate f o p

theorem exact_f163969f8e50 : type_of% @Option.exists_mem_map := by
  intro α β f o p
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.existsMemMap certificate f o p

theorem exact_deacbc7da7de : type_of% @Option.coe_get := by
  intro α o h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.coeGet certificate o h

theorem exact_59c37bc94be1 : type_of% @Option.bind_congr' := by
  intro α β f g x y hx hf
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.bindCongr certificate f g x y hx hf

theorem exact_f8be948e3c08 : type_of% @Option.bind_eq_bind' := by
  intro α β f x
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.bindEq certificate f x

theorem exact_fda14dff3583 : type_of% @Option.mem_pmem := by
  intro α β p f x a h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.memPmap certificate f x a h ha

theorem exact_44eabddba62c : type_of% @Option.pmap_bind := by
  intro α β γ x g p f H H'
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.pmapBind certificate x g f H H'

theorem exact_2e2d356230c8 : type_of% @Option.bind_pmap := by
  intro α β γ p f x g H
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.bindPmap certificate f x g H

theorem exact_791979196f75 : type_of% @Option.pbind_eq_none := by
  intro α β x f h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.pbindNone certificate x f h

theorem exact_ffa01f5286c9 : ∀ {α:Type u} {β:Type v} {p:α→Prop} {f:(a:α)→p a→β} {x:Option (Option α)} (H:∀ (a:Option α),x=some a → ∀ a':α,a=some a' → p a'), (Option.pmap (Option.pmap f) x H).join=Option.pmap f x.join (fun a h=>H (some a) (Peanlib.OptionBasicExact.joinOriginCF x a h) a rfl) := by
  intro α β p f x H
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.joinPmap certificate f x H

theorem exact_287d4029c1e9 : ∀ {α:Type u} {β:Type v} {p:α→Prop} {f:(a:α)→p a→β} {x:Option (Option α)} (H:∀ (a:Option α),x=some a → ∀ a':α,a=some a' → p a'), ((Option.pmap (Option.pmap f) x H).bind fun a=>a)=Option.pmap f x.join (fun a h=>H (some a) (Peanlib.OptionBasicExact.joinOriginCF x a h) a rfl) := by
  intro α β p f x H
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.pmapBindId certificate f x H

theorem exact_0cc636b54d6b : type_of% @Option.iget_mem := by
  intro α inst o h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.igetMem certificate o h

theorem exact_a9cca3670d8f : type_of% @Option.iget_of_mem := by
  intro α inst a o h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.igetOfMem certificate a o h

theorem exact_6e244cdef74a : type_of% @Option.getD_default_eq_iget := by
  intro α inst o
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.getDIget certificate o

theorem exact_d9a5a30c51a4 : type_of% @Option.casesOn'_none_coe := by
  intro α β f o
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.casesNoneCoe certificate f o

theorem exact_c471169d9c4c : type_of% @Option.casesOn'_eq_elim := by
  intro α β b f a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.casesEqElim certificate b f a

theorem exact_ec034d64afb6 : type_of% @Option.orElse_eq_some := by
  intro α o o' x
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.orElseSome certificate o o' x

theorem exact_bc4fbeee5b0e : type_of% @Option.orElse_eq_none := by
  intro α o o'
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.orElseNone certificate o o'

theorem exact_2571691ee679 : type_of% @Option.elim_none_some := by
  intro α β f i
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.elimNoneSome certificate f i

theorem exact_d7d1ffc00b96 : type_of% @Option.elim_comp := by
  intro α β γ h f x i
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.elimComp certificate h f x i

theorem exact_b6dda6fd4f4d : type_of% @Option.elim_comp₂ := by
  intro α β γ h f x g y i
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.elimComp2 certificate h f x g y i

theorem exact_60fc24093a2e : type_of% @Option.elim_apply := by
  intro α β γ f x i y
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.elimApply certificate f x i y

theorem exact_3266ea7231dc : type_of% @Option.elim'_eq_elim := by
  intro α β b f a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.elimPrimeEq certificate b f a

theorem exact_c75ccdd44942 : type_of% @Option.none_eq_map_iff := by
  intro α β x f
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.noneEqMap certificate x f

theorem exact_b0ae91e568dc : type_of% @Option.some_eq_map_iff := by
  intro α β b x f
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionBasicExact.someEqMap certificate b x f
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_670dbf807100
#print axioms Peanlib.FinFunctionExact.exact_7c4cfea77729
#print axioms Peanlib.FinFunctionExact.exact_b33ccfa1efe7
#print axioms Peanlib.FinFunctionExact.exact_f163969f8e50
#print axioms Peanlib.FinFunctionExact.exact_deacbc7da7de
#print axioms Peanlib.FinFunctionExact.exact_59c37bc94be1
#print axioms Peanlib.FinFunctionExact.exact_f8be948e3c08
#print axioms Peanlib.FinFunctionExact.exact_fda14dff3583
#print axioms Peanlib.FinFunctionExact.exact_44eabddba62c
#print axioms Peanlib.FinFunctionExact.exact_2e2d356230c8
#print axioms Peanlib.FinFunctionExact.exact_791979196f75
#print axioms Peanlib.FinFunctionExact.exact_ffa01f5286c9
#print axioms Peanlib.FinFunctionExact.exact_287d4029c1e9
#print axioms Peanlib.FinFunctionExact.exact_0cc636b54d6b
#print axioms Peanlib.FinFunctionExact.exact_a9cca3670d8f
#print axioms Peanlib.FinFunctionExact.exact_6e244cdef74a
#print axioms Peanlib.FinFunctionExact.exact_d9a5a30c51a4
#print axioms Peanlib.FinFunctionExact.exact_c471169d9c4c
#print axioms Peanlib.FinFunctionExact.exact_ec034d64afb6
#print axioms Peanlib.FinFunctionExact.exact_bc4fbeee5b0e
#print axioms Peanlib.FinFunctionExact.exact_2571691ee679
#print axioms Peanlib.FinFunctionExact.exact_d7d1ffc00b96
#print axioms Peanlib.FinFunctionExact.exact_b6dda6fd4f4d
#print axioms Peanlib.FinFunctionExact.exact_60fc24093a2e
#print axioms Peanlib.FinFunctionExact.exact_3266ea7231dc
#print axioms Peanlib.FinFunctionExact.exact_c75ccdd44942
#print axioms Peanlib.FinFunctionExact.exact_b0ae91e568dc
