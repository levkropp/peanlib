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
import ChainReverseExact
import ChainTransportExact
import ChainTransitiveExact
import ChainPropagationExact
import Mathlib.Data.List.Chain
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e693643ba4d8 : type_of% @List.IsChain.imp_of_mem_tail_imp := by
  intro α R S l H h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.impTail certificate R S l H h

theorem exact_923ed54a477d : type_of% @List.IsChain.imp_of_mem_imp := by
  intro α R S l H h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.impMem certificate R S l H h

theorem exact_af0ece95b762 : type_of% @List.IsChain.iff := by
  intro α R S H l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.iffRel certificate R S l H

theorem exact_fd778e0391a1 : type_of% @List.IsChain.iff_of_mem_imp := by
  intro α R S l H
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.iffMem certificate R S l H

theorem exact_0ecdfc65db39 : type_of% @List.IsChain.iff_of_mem_tail_imp := by
  intro α R S l H
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.iffTail certificate R S l H

theorem exact_267db875ec82 : type_of% @List.IsChain.iff_mem := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.iffMemSelf certificate R l

theorem exact_17405ddaa718 : type_of% @List.IsChain.iff_mem_mem_tail := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.iffTailSelf certificate R l

theorem exact_eca80653bc09 : type_of% @List.isChain_map := by
  intro α β R f l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.mapIff certificate R f l

theorem exact_116fdaca592a : type_of% @List.isChain_of_isChain_map := by
  intro α β R S f H l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.impRel certificate _ R l H ((Peanlib.ChainTransportExact.mapIff certificate S f l).mp h)

theorem exact_4ab370c08914 : type_of% @List.isChain_map_of_isChain := by
  intro α β R S f H l h
  have certificate := Replay.exportedNegative
  exact (Peanlib.ChainTransportExact.mapIff certificate S f l).mpr (Peanlib.ChainTransportExact.impRel certificate R _ l H h)

theorem exact_278fa5cdf880 : type_of% @List.isChain_cons_map := by
  intro α β R f l b
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.mapIff certificate R f (b::l)

theorem exact_fc5aeab98809 : type_of% @List.isChain_cons_of_isChain_cons_map := by
  intro α β R a S f H l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.impRel certificate _ R (a::l) H ((Peanlib.ChainTransportExact.mapIff certificate S f (a::l)).mp h)

theorem exact_6dba7e3c543d : type_of% @List.isChain_cons_map_of_isChain_cons := by
  intro α β R a S f H l h
  have certificate := Replay.exportedNegative
  exact (Peanlib.ChainTransportExact.mapIff certificate S f (a::l)).mpr (Peanlib.ChainTransportExact.impRel certificate R _ (a::l) H h)

theorem exact_78c488a9b19b : type_of% @List.isChain_pmap := by
  intro α β S p f l hl
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.pmapIff certificate S f l hl

theorem exact_d3726f289396 : type_of% @List.isChain_pmap_of_isChain := by
  intro α β R S p f H l h hl
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.pmapOfChain certificate R S f l hl H h

theorem exact_26fef58b69dd : type_of% @List.isChain_of_isChain_pmap := by
  intro α β R S p f l hl h H
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.chainOfPmap certificate R S f l hl H h

theorem exact_b257e0e078b7 : type_of% @List.isChain_cons_pmap := by
  intro α β R p f l hl a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.consPmapIff certificate R f a l ha hl

theorem exact_b1c8aef2fd5e : type_of% @List.isChain_cons_pmap_of_isChain_cons := by
  intro α β R S p f H l a ha h hl
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.consPmapOfChain certificate R S f a l ha hl H h

theorem exact_48d98d4a2b7c : type_of% @List.isChain_cons_of_isChain_cons_pmap := by
  intro α β R S p f l hl a ha h H
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.chainOfConsPmap certificate R S f a l ha hl H h

theorem exact_f5d13eadfd11 : type_of% @List.IsChain.sublist := by
  intro α R l r inst hr h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.sublistChain certificate R h hr

theorem exact_c9f779de620d : type_of% @List.IsChain.rel_cons := by
  intro α R l a b inst h hb
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.relCons certificate R a b l h hb

theorem exact_1ec2f50ac3cc : type_of% @List.IsChain.tail := by
  intro α R l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.chainTail certificate R l h

theorem exact_c0647d7d6b61 : type_of% @List.IsChain.rel_head := by
  intro α R a b l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransportExact.headRel certificate R a b l h

theorem exact_6b1c9e852024 : type_of% @List.IsChain.rel_head? := by
  intro α R a l h b hb
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.relHeadQ certificate R a l h b hb

theorem exact_76750d43415a : type_of% @List.IsChain.cons := by
  intro α R a l h H
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.consQ certificate R a l h H

theorem exact_32b5b398e427 : type_of% @List.IsChain.cons_of_ne_nil := by
  intro α R a l hn h hr
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.relHead certificate R a l hn h hr

theorem exact_1d3678b0a27d : type_of% @List.isChain_cons := by
  intro α R a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.consIff certificate R a l

theorem exact_0fb85ad8312a : type_of% @List.IsChain.imp_head := by
  intro α R a b H l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.headImp certificate R a b l H h

theorem exact_cac2bac66ef1 : type_of% @List.isChain_pair := by
  intro α R a b
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.pairIff certificate R a b

theorem exact_58c0a8f95741 : type_of% @List.isChain_cons_iff := by
  intro α R a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.consCases certificate R a l

theorem exact_59aa226d0612 : type_of% @List.isChain_iff_forall₂ := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.forall2Iff certificate R l

theorem exact_cef43c40b45b : type_of% @List.isChain_cons_iff_forall₂ := by
  intro α R l a
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.forall2ConsIff certificate R a l

theorem exact_229a12fa1ae4 : type_of% @List.isChain_cons_append_singleton_iff_forall₂ := by
  intro α R l a b
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainTransitiveExact.forall2AppendOne certificate R a b l

theorem exact_9bc623ed38c6 : type_of% @List.IsChain.induction := by
  intro α R p l h H ini x hx
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.forward certificate R p l h @H ini x hx

theorem exact_9da523f2c87c : type_of% @List.IsChain.cons_induction := by
  intro α R a p l h H ini x hx
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.forwardCons certificate R p a l h @H ini x hx

theorem exact_a0dae125e5c9 : ∀ {α:Type u} {R:α→α→Prop} {a b:α} (p:α→Prop) (l:List α), (l++[b]).IsChain R → (l++[b]).head (Peanlib.LastBoundaryExact.appendNonempty l [b] (fun e=>nomatch e))=a → (∀ ⦃x y:α⦄,R x y→p x→p y) → p a → ∀ x∈l++[b],p x := by
  intro α R a b p l h e H ini x hx
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.forwardAppend certificate R p a b l h e @H ini x hx

theorem exact_ba452506fcb1 : ∀ {α:Type u} {R:α→α→Prop} {a b:α} (p:α→Prop) (l:List α), (l++[b]).IsChain R → (l++[b]).head (Peanlib.LastBoundaryExact.appendNonempty l [b] (fun e=>nomatch e))=a → (∀ ⦃x y:α⦄,R x y→p x→p y) → p a → p b := by
  intro α R a b p l h e H ini
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.forwardAppend certificate R p a b l h e @H ini b (Peanlib.ChainTransportExact.memAppendRight l (.head []))

theorem exact_48b05de596cb : type_of% @List.IsChain.backwards_induction := by
  intro α R p l h H fin x hx
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.backward certificate R p l h @H fin x hx

theorem exact_d50c4136b503 : type_of% @List.IsChain.backwards_concat_induction := by
  intro α R b p l h H fin x hx
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.backwardAppend certificate R p b l h @H fin x hx

theorem exact_a6bcb6585fb4 : type_of% @List.IsChain.backwards_cons_induction := by
  intro α R a b p l h e H fin x hx
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.backwardCons certificate R p a b l h e @H fin x hx

theorem exact_d8f1399a9a59 : type_of% @List.IsChain.backwards_cons_induction_head := by
  intro α R a b p l h e H fin
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.backwardCons certificate R p a b l h e @H fin a (.head _)

theorem exact_b21dbf26b3b6 : type_of% @List.isChain_attachWith := by
  intro α l p hl R
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.attachIff certificate p l hl R

theorem exact_9289405d7d79 : type_of% @List.isChain_attach := by
  intro α l R
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.attachIff certificate (fun x=>x∈l) l (fun _ h=>h) R

theorem exact_7f66618f15b5 : type_of% @List.IsChain.isChain_cons := by
  intro α R l a h H
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.consHeadRule certificate R a l h H

theorem exact_65c87c4667f3 : type_of% @List.isChain_replicate_of_rel := by
  intro α R n a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.chainRep certificate R a n h

theorem exact_f86f26065355 : type_of% @List.isChain_eq_iff_eq_replicate := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.eqChain certificate l

theorem exact_2831bbea5991 : type_of% @List.isChain_cons_eq_iff_eq_replicate := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.eqChainCons certificate a l

theorem exact_000024df4892 : type_of% @List.exists_isChain_cons_of_relationReflTransGen := by
  intro α R a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.chainClosure certificate R a b h

theorem exact_a955e462cf12 : type_of% @List.exists_isChain_ne_nil_of_relationReflTransGen := by
  intro α R a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.closureNonempty certificate R a b h

theorem exact_9fc5cdf368ed : type_of% @List.relationReflTransGen_of_exists_isChain := by
  intro α R l h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.relationClosure certificate R l h hn

theorem exact_4543e7993c94 : type_of% @List.relationReflTransGen_of_exists_isChain_cons := by
  intro α R a b l h e
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.reverseRelationClosure certificate R a b l h e

theorem exact_eb643cf5dd7b : ∀ {α:Type u} {R:α→α→Prop} {l:List α}, l.IsChain R → ∀ hn:l.dropLast≠[], R (l.dropLast.getLast hn) (l.getLast (fun e=>hn (congrArg List.dropLast e))) := by
  intro α R l h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainPropagationExact.relLastTwo certificate R l h hn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e693643ba4d8
#print axioms Peanlib.FinFunctionExact.exact_923ed54a477d
#print axioms Peanlib.FinFunctionExact.exact_af0ece95b762
#print axioms Peanlib.FinFunctionExact.exact_fd778e0391a1
#print axioms Peanlib.FinFunctionExact.exact_0ecdfc65db39
#print axioms Peanlib.FinFunctionExact.exact_267db875ec82
#print axioms Peanlib.FinFunctionExact.exact_17405ddaa718
#print axioms Peanlib.FinFunctionExact.exact_eca80653bc09
#print axioms Peanlib.FinFunctionExact.exact_116fdaca592a
#print axioms Peanlib.FinFunctionExact.exact_4ab370c08914
#print axioms Peanlib.FinFunctionExact.exact_278fa5cdf880
#print axioms Peanlib.FinFunctionExact.exact_fc5aeab98809
#print axioms Peanlib.FinFunctionExact.exact_6dba7e3c543d
#print axioms Peanlib.FinFunctionExact.exact_78c488a9b19b
#print axioms Peanlib.FinFunctionExact.exact_d3726f289396
#print axioms Peanlib.FinFunctionExact.exact_26fef58b69dd
#print axioms Peanlib.FinFunctionExact.exact_b257e0e078b7
#print axioms Peanlib.FinFunctionExact.exact_b1c8aef2fd5e
#print axioms Peanlib.FinFunctionExact.exact_48d98d4a2b7c
#print axioms Peanlib.FinFunctionExact.exact_f5d13eadfd11
#print axioms Peanlib.FinFunctionExact.exact_c9f779de620d
#print axioms Peanlib.FinFunctionExact.exact_1ec2f50ac3cc
#print axioms Peanlib.FinFunctionExact.exact_c0647d7d6b61
#print axioms Peanlib.FinFunctionExact.exact_6b1c9e852024
#print axioms Peanlib.FinFunctionExact.exact_76750d43415a
#print axioms Peanlib.FinFunctionExact.exact_32b5b398e427
#print axioms Peanlib.FinFunctionExact.exact_1d3678b0a27d
#print axioms Peanlib.FinFunctionExact.exact_0fb85ad8312a
#print axioms Peanlib.FinFunctionExact.exact_cac2bac66ef1
#print axioms Peanlib.FinFunctionExact.exact_58c0a8f95741
#print axioms Peanlib.FinFunctionExact.exact_59aa226d0612
#print axioms Peanlib.FinFunctionExact.exact_cef43c40b45b
#print axioms Peanlib.FinFunctionExact.exact_229a12fa1ae4
#print axioms Peanlib.FinFunctionExact.exact_9bc623ed38c6
#print axioms Peanlib.FinFunctionExact.exact_9da523f2c87c
#print axioms Peanlib.FinFunctionExact.exact_a0dae125e5c9
#print axioms Peanlib.FinFunctionExact.exact_ba452506fcb1
#print axioms Peanlib.FinFunctionExact.exact_48b05de596cb
#print axioms Peanlib.FinFunctionExact.exact_d50c4136b503
#print axioms Peanlib.FinFunctionExact.exact_a6bcb6585fb4
#print axioms Peanlib.FinFunctionExact.exact_d8f1399a9a59
#print axioms Peanlib.FinFunctionExact.exact_b21dbf26b3b6
#print axioms Peanlib.FinFunctionExact.exact_9289405d7d79
#print axioms Peanlib.FinFunctionExact.exact_7f66618f15b5
#print axioms Peanlib.FinFunctionExact.exact_65c87c4667f3
#print axioms Peanlib.FinFunctionExact.exact_f86f26065355
#print axioms Peanlib.FinFunctionExact.exact_2831bbea5991
#print axioms Peanlib.FinFunctionExact.exact_000024df4892
#print axioms Peanlib.FinFunctionExact.exact_a955e462cf12
#print axioms Peanlib.FinFunctionExact.exact_9fc5cdf368ed
#print axioms Peanlib.FinFunctionExact.exact_4543e7993c94
#print axioms Peanlib.FinFunctionExact.exact_eb643cf5dd7b
