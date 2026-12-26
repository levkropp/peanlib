import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicSublist.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_sublist_0",
    "List.cons_sublist_cons'",
    "∀ {α:Type u} {l t:List α} {a b:α},(a::l).Sublist (b::t)↔(a::l).Sublist t ∨ a=b ∧ l.Sublist t",
    "\n  intro α l t a b\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicConsSublistIffPA shift unshift zero a b l t"
  ],
  [
    "basic_sublist_1",
    "List.sublist_cons_of_sublist",
    "∀ {α:Type u} {l t:List α} (a:α),l.Sublist t→l.Sublist (a::t)",
    "\n  intro α l t a h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingSkipPA shift l t a (basicSubToEmbedPA shift unshift zero h))"
  ],
  [
    "basic_sublist_2",
    "List.sublist_singleton",
    "∀ {α:Type u} {l:List α} {a:α},l.Sublist [a]↔l=[] ∨ l=[a]",
    "\n  intro α l a\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  exact basicSubSingletonPA shift unshift zero s a l"
  ],
  [
    "basic_sublist_3",
    "List.Sublist.antisymm",
    "∀ {α:Type u} {l t:List α} ,l.Sublist t→t.Sublist l→l=t",
    "\n  intro α l t h g\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have unique : BasicLenUnique := by\n    intro n m h g\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro law _\n    exact bad (law n m h g)\n  exact basicSubAntisymmPA s unique h g"
  ],
  [
    "basic_sublist_4",
    "List.Sublist.of_cons_of_ne",
    "∀ {α:Type u} {l t:List α} {a b:α},a≠b→(a::l).Sublist (b::t)→(a::l).Sublist t",
    "\n  intro α l t a b ne h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact ((basicConsSublistIffPA shift unshift zero a b l t).mp h).elim id (fun e=>False.elim (ne e.1))"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-sublist",sharedReceipt:"list-sort-insert-core",host,cases,description:"Actual native List.Sublist equivalence to finite strict monotone index embeddings with verified PA successor/unshift and bound, source cons split/drop, singleton and length antisymmetry."})
