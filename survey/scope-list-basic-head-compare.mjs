import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicEndRead.lean.inc')+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeListBasicElem.lean.inc')+'\n'+read('survey/ScopeListBasicHead.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_head_0",
    "List.head!_nil",
    "∀ {α:Type u} [Inhabited α] ,([]:List α).head! = default",
    "\n  intro α inst\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangOptPA zero ([]:List α)"
  ],
  [
    "basic_head_1",
    "List.head!_eq_head?_getD",
    "∀ {α:Type u} [Inhabited α] (l:List α),l.head! = l.head?.getD default",
    "\n  intro α inst l\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangOptPA zero l"
  ],
  [
    "basic_head_2",
    "List.head!_eq_head?",
    "∀ {α:Type u} [Inhabited α] (l:List α),l.head! = l.head?.getD default",
    "\n  intro α inst l\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangOptPA zero l"
  ],
  [
    "basic_head_3",
    "List.surjective_head!",
    "∀ {α:Type u} [Inhabited α] ,Function.Surjective (@List.head! α _ )",
    "\n  intro α inst a\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact ⟨[a],basicHeadBangValuePA zero [a] (fun h=>nomatch h)⟩"
  ],
  [
    "basic_head_4",
    "List.surjective_head?",
    "∀ {α:Type u} ,Function.Surjective (@List.head? α)",
    "\n  intro α o\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  cases o with\n  | none=>exact ⟨[],rfl⟩\n  | some a=>exact ⟨[a],(basicHeadOptCF [a]).trans (rotGetSome [a] 0 ((nLtIff _ _).mp (zero 0)))⟩"
  ],
  [
    "basic_head_5",
    "List.surjective_tail",
    "∀ {α:Type u} ,Function.Surjective (@List.tail α)",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  cases l with\n  | nil=>exact ⟨[],rfl⟩\n  | cons a l=>exact ⟨a::a::l,basicExtGetPA shift zero (a::l) (a::l) rfl (fun i hi hj=>rfl)⟩"
  ],
  [
    "basic_head_6",
    "List.eq_cons_of_mem_head?",
    "∀ {α:Type u} {a:α} {l:List α},a∈l.head?→l=a::l.tail",
    "\n  intro α a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicEqHeadTailPA shift zero l a h"
  ],
  [
    "basic_head_7",
    "List.head!_cons",
    "∀ {α:Type u} [Inhabited α] (a:α) (l:List α),(a::l).head! = a",
    "\n  intro α inst a l\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangValuePA zero (a::l) (fun h=>nomatch h)"
  ],
  [
    "basic_head_8",
    "List.head!_append",
    "∀ {α:Type u} [Inhabited α] (t:List α) {l:List α},l≠[]→(l++t).head! = l.head!",
    "\n  intro α inst t l h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangAppendPA zero l t h"
  ],
  [
    "basic_head_9",
    "List.mem_head?_append_of_mem_head?",
    "∀ {α:Type u} {l t:List α} {a:α},a∈l.head?→a∈(l++t).head?",
    "\n  intro α l t a h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadMemAppendPA zero l t a h"
  ],
  [
    "basic_head_10",
    "List.head?_append_of_ne_nil",
    "∀ {α:Type u} (l:List α) {t:List α},l≠[]→(l++t).head?=l.head?",
    "\n  intro α l t h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadAppendPA zero l t h"
  ],
  [
    "basic_head_11",
    "List.tail_append_singleton_of_ne_nil",
    "∀ {α:Type u} {a:α} {l:List α},l≠[]→(l++[a]).tail=l.tail++[a]",
    "\n  intro α a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicTailAppendPA shift zero l a h"
  ],
  [
    "basic_head_12",
    "List.cons_head?_tail",
    "∀ {α:Type u} {l:List α} {a:α},a∈l.head?→a::l.tail=l",
    "\n  intro α l a h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicEqHeadTailPA shift zero l a h).symm"
  ],
  [
    "basic_head_13",
    "List.head!_mem_head?",
    "∀ {α:Type u} [Inhabited α] {l:List α},l≠[]→l.head!∈l.head?",
    "\n  intro α inst l h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangMemPA zero l h"
  ],
  [
    "basic_head_14",
    "List.cons_head!_tail",
    "∀ {α:Type u} [Inhabited α] {l:List α},l≠[]→l.head!::l.tail=l",
    "\n  intro α inst l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicEqHeadTailPA shift zero l l.head! (basicHeadBangMemPA zero l h)).symm"
  ],
  [
    "basic_head_15",
    "List.head!_mem_self",
    "∀ {α:Type u} [Inhabited α] {l:List α},l≠[]→l.head!∈l",
    "\n  intro α inst l h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadBangMemSelfPA unshift zero l h"
  ],
  [
    "basic_head_16",
    "List.eq_nil_or_concat'",
    "∀ {α:Type u} (l:List α),l=[] ∨ ∃ t:List α,∃ b:α,l=t++[b]",
    "\n  intro α l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  cases l with\n  | nil=>exact Or.inl rfl\n  | cons a l=>obtain ⟨t,e⟩:=basicLastDecompPA unshift (a::l) (fun h=>nomatch h);exact Or.inr ⟨t,_,e⟩"
  ],
  [
    "basic_head_17",
    "List.head?_flatten_replicate",
    "∀ {α:Type u} {n:Nat},n≠0→∀ l:List α,(List.replicate n l).flatten.head?=l.head?",
    "\n  intro α n h l\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadRepeatPA zero n h l"
  ],
  [
    "basic_head_18",
    "List.getLast?_flatten_replicate",
    "∀ {α:Type u} {n:Nat},n≠0→∀ l:List α,(List.replicate n l).flatten.getLast?=l.getLast?",
    "\n  intro α n h l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLastRepeatPA unshift n h l"
  ],
  [
    "basic_head_19",
    "List.insert_neg",
    "∀ {α:Type u} [DecidableEq α] {a:α} {l:List α},a∉l→l.insert a=a::l",
    "\n  intro α inst a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicInsertNegPA shift zero unshift a l h"
  ],
  [
    "basic_head_20",
    "List.insert_pos",
    "∀ {α:Type u} [DecidableEq α] {a:α} {l:List α},a∈l→l.insert a=l",
    "\n  intro α inst a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicInsertPosPA shift zero unshift a l h"
  ],
  [
    "basic_head_21",
    "List.notMem_of_subset",
    "∀ {α:Type u} {l t:List α},l⊆t→∀ {a:α},a∉t→a∉l",
    "\n  intro α l t h a ha hm\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  obtain ⟨i,e⟩:=basicMemGetPA shift zero hm\n  exact ha (h (e ▸ basicGetMemPA unshift l i))"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-head",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native finite List head/bang/optional/tail witnesses and concat decomposition, repeat-flatten endpoints and finite decidable insertion with genuine PA bounded index/member transport."})
