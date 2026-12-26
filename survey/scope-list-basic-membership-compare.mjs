import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeListBasicMembership.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_mem_0",
    "List.cons_injective",
    "∀ {α:Type u} {a:α},Function.Injective (List.cons a)",
    "\n  intro α a l t e\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicAppendRightInjPA shift zero [a] l t e"
  ],
  [
    "basic_mem_1",
    "List.singleton_injective",
    "∀ {α:Type u} ,Function.Injective (fun a:α=>[a])",
    "\n  intro α a b e\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have he : ([a]:List α)=[b] := e\n  have hm : a∈([a]:List α) := List.Mem.head []\n  exact (basicSingletonMemPA shift unshift zero a b).mp (he ▸ hm)"
  ],
  [
    "basic_mem_2",
    "List.mem_pair",
    "∀ {α:Type u} {a b c:α},a∈[b,c]↔a=b ∨ a=c",
    "\n  intro α a b c\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have h:=basicConsMemPA shift unshift zero a b [c]\n  have g:=basicSingletonMemPA shift unshift zero a c\n  exact ⟨fun e=>(h.mp e).elim Or.inl (fun e=>Or.inr (g.mp e)),fun e=>h.mpr (e.elim Or.inl (fun e=>Or.inr (g.mpr e)))⟩"
  ],
  [
    "basic_mem_3",
    "List.mem_pure",
    "∀ {α:Type u} (x y:α),x∈([y]:List α)↔x=y",
    "\n  intro α x y\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicSingletonMemPA shift unshift zero x y"
  ],
  [
    "basic_mem_4",
    "List.mem_map_of_injective",
    "∀ {α:Type u} {β:Type v} {f:α→β},Function.Injective f→∀ {a:α} {l:List α},f a∈l.map f↔a∈l",
    "\n  intro α β f inj a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicMapMemInjPA shift unshift zero f inj l a"
  ],
  [
    "basic_mem_5",
    "Function.Involutive.exists_mem_and_apply_eq_iff",
    "∀ {α:Type u} {f:α→α},Function.Involutive f→∀ (x:α) (l:List α),(∃ y,y∈l ∧ f y=x)↔f x∈l",
    "\n  intro α f inv x l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicMapMemPA shift unshift zero f l x).symm.trans (basicMapMemInvPA shift unshift zero f inv l x)"
  ],
  [
    "basic_mem_6",
    "List.mem_map_of_involutive",
    "∀ {α:Type u} {f:α→α},Function.Involutive f→∀ {a:α} {l:List α},a∈l.map f↔f a∈l",
    "\n  intro α f inv a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicMapMemInvPA shift unshift zero f inv l a"
  ],
  [
    "basic_mem_7",
    "List.cons_subset_of_subset_of_mem",
    "∀ {α:Type u} {a:α} {l m:List α},a∈m→l⊆m→a::l⊆m",
    "\n  intro α a l m ha h b hb\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact ((basicConsMemPA shift unshift zero b a l).mp hb).elim (fun e=>e.symm ▸ ha) (fun hl=>h hl)"
  ],
  [
    "basic_mem_8",
    "List.append_subset_of_subset_of_subset",
    "∀ {α:Type u} {l t s:List α},l⊆s→t⊆s→l++t⊆s",
    "\n  intro α l t s hl ht a h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact ((basicAppendMemPA shift unshift zero outside l t a).mp h).elim (fun h=>hl h) (fun h=>ht h)"
  ],
  [
    "basic_mem_9",
    "List.map_subset_iff",
    "∀ {α:Type u} {β:Type v} {l t:List α} (f:α→β),Function.Injective f→(l.map f⊆t.map f↔l⊆t)",
    "\n  intro α β l t f inj\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  constructor\n  · intro h a ha;exact (basicMapMemInjPA shift unshift zero f inj t a).mp (h ((basicMapMemInjPA shift unshift zero f inj l a).mpr ha))\n  · intro h b hb;obtain ⟨a,ha,e⟩:=(basicMapMemPA shift unshift zero f l b).mp hb;exact (basicMapMemPA shift unshift zero f t b).mpr ⟨a,h ha,e⟩"
  ],
  [
    "basic_mem_10",
    "List.forall_mem_of_forall_mem_cons",
    "∀ {α:Type u} {p:α→Prop} {a:α} {l:List α},(∀ x∈a::l,p x)→∀ x∈l,p x",
    "\n  intro α p a l h x hx\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx))"
  ],
  [
    "basic_mem_11",
    "List.exists_mem_cons_of",
    "∀ {α:Type u} {p:α→Prop} {a:α} (l:List α),p a→∃ x,x∈a::l ∧ p x",
    "\n  intro α p a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicConsExistsPA shift unshift zero p a l).mpr (Or.inl h)"
  ],
  [
    "basic_mem_12",
    "List.exists_mem_cons_of_exists",
    "∀ {α:Type u} {p:α→Prop} {a:α} {l:List α},(∃ x,x∈l ∧ p x)→∃ x,x∈a::l ∧ p x",
    "\n  intro α p a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicConsExistsPA shift unshift zero p a l).mpr (Or.inr h)"
  ],
  [
    "basic_mem_13",
    "List.or_exists_of_exists_mem_cons",
    "∀ {α:Type u} {p:α→Prop} {a:α} {l:List α},(∃ x,x∈a::l ∧ p x)→p a ∨ ∃ x,x∈l ∧ p x",
    "\n  intro α p a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicConsExistsPA shift unshift zero p a l).mp h"
  ],
  [
    "basic_mem_14",
    "List.exists_mem_cons_iff",
    "∀ {α:Type u} (p:α→Prop) (a:α) (l:List α),(∃ x,x∈a::l ∧ p x)↔p a ∨ ∃ x,x∈l ∧ p x",
    "\n  intro α p a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicConsExistsPA shift unshift zero p a l"
  ],
  [
    "basic_mem_15",
    "Decidable.List.eq_or_ne_mem_of_mem",
    "∀ {α:Type u} [DecidableEq α] {a b:α} {l:List α},a∈b::l→a=b ∨ a≠b ∧ a∈l",
    "\n  intro α inst a b l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  by_cases e:a=b\n  · exact Or.inl e\n  · exact Or.inr ⟨e,((basicConsMemPA shift unshift zero a b l).mp h).elim (fun e'=>False.elim (e e')) id⟩"
  ],
  [
    "basic_mem_16",
    "List.append_right_injective",
    "∀ {α:Type u} (s:List α),Function.Injective (fun t=>s++t)",
    "\n  intro α s l t e\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicAppendRightInjPA shift zero s l t e"
  ],
  [
    "basic_mem_17",
    "List.append_left_injective",
    "∀ {α:Type u} (s:List α),Function.Injective (fun t=>t++s)",
    "\n  intro α s l t e\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicAppendLeftInjPA shift zero s l t e"
  ],
  [
    "basic_mem_18",
    "List.append_cons_inj_of_notMem",
    "∀ {α:Type u} {l t r s:List α} {a b:α},b∉l→b∉r→(l++a::r=t++b::s↔l=t ∧ a=b ∧ r=s)",
    "\n  intro α l t r s a b hl hr\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact ⟨basicSeparatorPA shift unshift zero outside l t r s a b hl hr,fun ⟨el,ea,er⟩=>by cases el;cases ea;cases er;rfl⟩"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-membership",sharedReceipt:"list-sort-insert-core",host,cases,description:"Full native finite list membership and mapping/cons/append/subset; exact finite index witnesses, append split and absent-bound PA transport, cancellation and unique separator."})
