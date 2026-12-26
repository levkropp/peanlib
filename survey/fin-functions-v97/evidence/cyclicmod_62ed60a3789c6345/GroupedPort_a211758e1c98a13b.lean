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
import FinTupleRepeat
import CycleNextExact
import CycleModExact
import Mathlib.Data.List.Cycle
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_43f0458e46ce : type_of% @List.mem_of_nextOr_ne := by
  intro α inst l a d h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.memOfNextOr (Peanlib.CycleModExact.rangeCert certificate) a d l h

theorem exact_f9bb64cb0073 : type_of% @List.nextOr_mem := by
  intro α inst l a d h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrMem (Peanlib.CycleModExact.rangeCert certificate) a d l h

theorem exact_68a4db9c557f : type_of% @List.nextOr_eq_nextOr_of_mem_dropLast := by
  intro α inst l a d e h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrEqDefault (Peanlib.CycleModExact.rangeCert certificate) a d e l h

theorem exact_53b463fa2c99 : type_of% @List.nextOr_concat := by
  intro α inst l a d h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrAppend (Peanlib.CycleModExact.rangeCert certificate) a d l h

theorem exact_3f2e7f46cd49 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α}, a∈l.dropLast → ∀ d:α, some (l.nextOr a d)=Peanlib.CycleNextExact.readOpt l (l.idxOf a+1) := by
  intro α inst l a h d
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrOpt (Peanlib.CycleModExact.rangeCert certificate) a d l h

theorem exact_429195f4e779 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α} (h:a∈l.dropLast) (d:α),l.nextOr a d=l.get ⟨l.idxOf a+1,Peanlib.CycleNextExact.dropLastBoundPlain a l h⟩ := by
  intro α inst l a h d
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrAt (Peanlib.CycleModExact.rangeCert certificate) a d l h

theorem exact_7e5bfb07b4ac : type_of% @List.nextOr_infix_of_mem_dropLast := by
  intro α inst l a h d
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrInfix (Peanlib.CycleModExact.rangeCert certificate) a d l h

theorem exact_4bbc43009d71 : type_of% @List.nextOr_getLast_of_notMem_dropLast := by
  intro α inst l hn h d
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextOrLast (Peanlib.CycleModExact.rangeCert certificate) l hn h d

theorem exact_44206da06ae3 : ∀ {α:Type u} [DecidableEq α] {l:List α} (hn:l≠[]),l.getLast hn∉l.dropLast → l.next (l.getLast hn) (Peanlib.CycleNextExact.lastMember l hn)=l.head hn := by
  intro α inst l hn h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextLast (Peanlib.CycleModExact.rangeCert certificate) l hn h

theorem exact_2719533145b4 : type_of% @List.next_mem := by
  intro α inst l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextMem (Peanlib.CycleModExact.rangeCert certificate) a l h

theorem exact_0ad6b03e64f5 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α} (ha:a∈l),l.next a ha=l.get ⟨(l.idxOf a+1)%l.length,Nat.mod_lt _ (Peanlib.CycleNextExact.lengthPos ha)⟩ := by
  intro α inst l a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.nextIndex certificate a l ha

theorem exact_bb4df84d1394 : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → ∀ (i:Nat) (hi:i<l.length), l.next (l.get ⟨i,hi⟩) (Peanlib.CycleNextExact.getMem l i hi)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ := by
  intro α inst l h i hi
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.nextAtIndex certificate l h i hi

theorem exact_42514522865b : ∀ {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]),l.Nodup → l.next (l.getLast hn) (Peanlib.CycleNextExact.lastMember l hn)=l.head hn := by
  intro α inst l hn h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.nextLastNodup certificate l hn h

theorem exact_43680a3de7a2 : type_of% @List.next_cons_cons_eq' := by
  intro α inst l a b z h e
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextConsEq' (Peanlib.CycleModExact.rangeCert certificate) a b z l h e

theorem exact_a58d9d0f2cfe : type_of% @List.next_cons_cons_eq := by
  intro α inst l a z h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextConsEq (Peanlib.CycleModExact.rangeCert certificate) a z l h

theorem exact_b81ae0cf2d08 : ∀ {α:Type u} [DecidableEq α] (l:List α) (a:α) (h:a∈l.dropLast) (b:α),a≠b → (b::l).next a (.tail b (Peanlib.CycleNextExact.memDropLastNative h))=l.next a (Peanlib.CycleNextExact.memDropLastNative h) := by
  intro α inst l a h b hne
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextConsShift (Peanlib.CycleModExact.rangeCert certificate) a b l h hne

theorem exact_1019b6398af6 : ∀ {α:Type u} [DecidableEq α] (l:List α) (a b:α),a≠b → a∉l → ∀ h:a∈b::l++[a],(b::l++[a]).next a h=b := by
  intro α inst l a b hne h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextConcat (Peanlib.CycleModExact.rangeCert certificate) a b l hne h ha

theorem exact_6cad7467131c : ∀ {α:Type u} [DecidableEq α] (l:List α) (a:α) (ha:a∈l) (b:α) (hh:a∈b::l),a≠b → a=(b::l).getLast (fun e=>nomatch e) → l.Nodup → (b::l).next a hh=b := by
  intro α inst l a ha b hh hne he hn
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleNextExact.nextGetLastCons (Peanlib.CycleModExact.rangeCert certificate) a b l ha hh hne he hn

theorem exact_17c55bfbe556 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α} (ha:a∈l),a≠l.head (Peanlib.CycleNextExact.nonemptyOfMem ha) → some (Peanlib.CycleModExact.prevCF l a ha)=Peanlib.CycleNextExact.readOpt l (l.idxOf a-1) := by
  intro α inst l a ha hne
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevAtOptHead certificate a l ha hne

theorem exact_49103bc716f2 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α} (ha:a∈l),a≠l.head (Peanlib.CycleNextExact.nonemptyOfMem ha) → Peanlib.CycleModExact.prevCF l a ha=l.get ⟨l.idxOf a-1,Peanlib.CycleModExact.predBoundPlain a l ha⟩ := by
  intro α inst l a ha hne
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevAtPredHead certificate a l ha hne

theorem exact_4efaf4b5aabf : ∀ {α:Type u} [DecidableEq α] (l:List α) (a:α) (h:a∈l),Peanlib.CycleModExact.prevCF l a h∈l := by
  intro α inst l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevMem certificate a l h

theorem exact_fe5290afdad5 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α} (ha:a∈l),Peanlib.CycleModExact.prevCF l a ha=l.get ⟨(l.idxOf a+(l.length-1))%l.length,Nat.mod_lt _ (Peanlib.CycleNextExact.lengthPos ha)⟩ := by
  intro α inst l a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevIndex certificate a l ha

theorem exact_8afccb5f7793 : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → ∀ (i:Nat) (hi:i<l.length), Peanlib.CycleModExact.prevCF l (l.get ⟨i,hi⟩) (Peanlib.CycleNextExact.getMem l i hi)=l.get ⟨(i+(l.length-1))%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ := by
  intro α inst l h i hi
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevAtIndex certificate l h i hi

theorem exact_0d08d515f6a4 : ∀ {α:Type u} [DecidableEq α] {l:List α} {a:α} (ha:a∈l),a≠l.head (Peanlib.CycleNextExact.nonemptyOfMem ha) → ([Peanlib.CycleModExact.prevCF l a ha,a]:List α).IsInfix l := by
  intro α inst l a ha hne
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevInfix certificate a l ha hne

theorem exact_32fba05e9e5e : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),Peanlib.CycleModExact.prevCF l (l.next a ha) (Peanlib.CycleNextExact.nextMemPlain a l ha)=a := by
  intro α inst l h a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevNext certificate l h a ha

theorem exact_9337a63195c4 : ∀ {α:Type u} [DecidableEq α] (l:List α),l.Nodup → ∀ (a:α) (ha:a∈l),l.next (Peanlib.CycleModExact.prevCF l a ha) (Peanlib.CycleModExact.prevMemPlain a l ha)=a := by
  intro α inst l h a ha
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.nextPrev certificate l h a ha

theorem exact_c2aef94a1c6a : ∀ {α:Type u} [DecidableEq α] (l:List α) (a b:α) (h:a∈b::l),a=b → Peanlib.CycleModExact.prevCF (b::l) a h=(b::l).getLast (fun e=>nomatch e) := by
  intro α inst l a b h e
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevHeadPA' certificate a b l h e

theorem exact_881900562727 : ∀ {α:Type u} [DecidableEq α] (l:List α) (a:α) (h:a∈a::l),Peanlib.CycleModExact.prevCF (a::l) a h=(a::l).getLast (fun e=>nomatch e) := by
  intro α inst l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevHeadPA certificate a l h

theorem exact_f7480fb8b1f4 : ∀ {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]),Peanlib.CycleModExact.prevCF l (l.head hn) (Peanlib.CycleNextExact.headMember l hn)=l.getLast hn := by
  intro α inst l hn
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevHeadValue certificate l hn (Peanlib.CycleNextExact.headMember l hn)

theorem exact_9dbf43140c7f : ∀ {α:Type u} [DecidableEq α] (l:List α) (a b z:α) (h:a∈b::z::l), a=b → Peanlib.CycleModExact.prevCF (b::z::l) a h=(z::l).getLast (fun e=>nomatch e) := by
  intro α inst l a b z h e
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevHeadPA' certificate a b (z::l) h e

theorem exact_af6d7bae749c : ∀ {α:Type u} [DecidableEq α] (l:List α) (a z:α) (h:a∈a::z::l),Peanlib.CycleModExact.prevCF (a::z::l) a h=(z::l).getLast (fun e=>nomatch e) := by
  intro α inst l a z h
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevHeadPA certificate a (z::l) h

theorem exact_22d3883c9b79 : ∀ {α:Type u} [DecidableEq α] (l:List α) (a b z:α) (h:a∈b::z::l), a≠b → a=z → Peanlib.CycleModExact.prevCF (b::z::l) a h=b := by
  intro α inst l a b z h h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevSecond' certificate a b z l h h1 h2

theorem exact_cfc5c0ddcd3e : ∀ {α:Type u} [DecidableEq α] (l:List α) (a b:α) (h:a∈b::a::l),a≠b → Peanlib.CycleModExact.prevCF (b::a::l) a h=b := by
  intro α inst l a b h hne
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevSecond certificate a b l h hne

theorem exact_dccea2bafc44 : ∀ {α:Type u} [DecidableEq α] (l:List α) (a b z:α) (h:a∈b::z::l), ∀ h1:a≠b,a≠z → Peanlib.CycleModExact.prevCF (b::z::l) a h=Peanlib.CycleModExact.prevCF (z::l) a (Peanlib.CycleNextExact.memTailOfNe h h1) := by
  intro α inst l a b z h h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.CycleModExact.prevSkip certificate a b z l h h1 h2
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_43f0458e46ce
#print axioms Peanlib.FinFunctionExact.exact_f9bb64cb0073
#print axioms Peanlib.FinFunctionExact.exact_68a4db9c557f
#print axioms Peanlib.FinFunctionExact.exact_53b463fa2c99
#print axioms Peanlib.FinFunctionExact.exact_3f2e7f46cd49
#print axioms Peanlib.FinFunctionExact.exact_429195f4e779
#print axioms Peanlib.FinFunctionExact.exact_7e5bfb07b4ac
#print axioms Peanlib.FinFunctionExact.exact_4bbc43009d71
#print axioms Peanlib.FinFunctionExact.exact_44206da06ae3
#print axioms Peanlib.FinFunctionExact.exact_2719533145b4
#print axioms Peanlib.FinFunctionExact.exact_0ad6b03e64f5
#print axioms Peanlib.FinFunctionExact.exact_bb4df84d1394
#print axioms Peanlib.FinFunctionExact.exact_42514522865b
#print axioms Peanlib.FinFunctionExact.exact_43680a3de7a2
#print axioms Peanlib.FinFunctionExact.exact_a58d9d0f2cfe
#print axioms Peanlib.FinFunctionExact.exact_b81ae0cf2d08
#print axioms Peanlib.FinFunctionExact.exact_1019b6398af6
#print axioms Peanlib.FinFunctionExact.exact_6cad7467131c
#print axioms Peanlib.FinFunctionExact.exact_17c55bfbe556
#print axioms Peanlib.FinFunctionExact.exact_49103bc716f2
#print axioms Peanlib.FinFunctionExact.exact_4efaf4b5aabf
#print axioms Peanlib.FinFunctionExact.exact_fe5290afdad5
#print axioms Peanlib.FinFunctionExact.exact_8afccb5f7793
#print axioms Peanlib.FinFunctionExact.exact_0d08d515f6a4
#print axioms Peanlib.FinFunctionExact.exact_32fba05e9e5e
#print axioms Peanlib.FinFunctionExact.exact_9337a63195c4
#print axioms Peanlib.FinFunctionExact.exact_c2aef94a1c6a
#print axioms Peanlib.FinFunctionExact.exact_881900562727
#print axioms Peanlib.FinFunctionExact.exact_f7480fb8b1f4
#print axioms Peanlib.FinFunctionExact.exact_9dbf43140c7f
#print axioms Peanlib.FinFunctionExact.exact_af6d7bae749c
#print axioms Peanlib.FinFunctionExact.exact_22d3883c9b79
#print axioms Peanlib.FinFunctionExact.exact_cfc5c0ddcd3e
#print axioms Peanlib.FinFunctionExact.exact_dccea2bafc44
