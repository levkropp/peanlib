import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Sort\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorInsert.lean.inc')+'\n'+read('survey/ScopeListSortInsert.lean.inc')+'\n'+read('survey/ScopeListSortMore.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc')+'\n'+read('survey/ScopeListSortIndex.lean.inc')+'\n'+read('survey/ScopeListSortIndexMore.lean.inc')+'\n'+read('survey/ScopeListSortRelations.lean.inc')+'\n'+read('survey/ScopeListSortOrderRelations.lean.inc')+'\n'+read('survey/ScopeListSortOfFn.lean.inc')+'\n'+read('survey/ScopeListSortUnique.lean.inc')+'\n'+read('survey/ScopeListSortOrderedUnique.lean.inc')+'\n'+read('survey/ScopeListSortLinear.lean.inc')+'\n'+read('survey/ScopeListSortStability.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "erase_refl",
    "List.erase_orderedInsert",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [DecidableEq α] [Std.Refl r] (x:α) (xs:List α),(List.orderedInsert r x xs).erase x=xs",
    "\n  intro α r inst eq refl x xs\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortEraseInsertReflPA shift zero r x xs"
  ],
  [
    "erase_absent",
    "List.erase_orderedInsert_of_notMem",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [DecidableEq α] {x:α} {xs:List α},x∉xs → (List.orderedInsert r x xs).erase x=xs",
    "\n  intro α r inst eq x xs h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortEraseInsertAbsentPA shift zero r x xs h"
  ],
  [
    "insert_erase",
    "List.orderedInsert_erase",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [DecidableEq α] [Std.Antisymm r] (x:α) (xs:List α),x∈xs → List.Pairwise r xs → List.orderedInsert r x (xs.erase x)=xs",
    "\n  intro α r inst eq anti x xs h hp\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertErasePA shift unshift zero r x xs h hp"
  ],
  [
    "cons_sublist",
    "List.cons_sublist_orderedInsert",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] {l c:List α} {a:α},List.Sublist c l → (∀ b∈c,r a b) → List.Sublist (a::c) (List.orderedInsert r a l)",
    "\n  intro α r inst l c a h ha\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortConsSublistInsertPA shift zero r a l c h ha"
  ],
  [
    "sublist_mono",
    "List.Sublist.orderedInsert_sublist",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [IsTrans α r] {as bs:List α} (x:α),List.Sublist as bs → List.Pairwise r bs → List.Sublist (List.orderedInsert r x as) (List.orderedInsert r x bs)",
    "\n  intro α r inst tr as bs x h hp\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortInsertSublistMonoPA shift unshift zero r x as bs h hp"
  ],
  [
    "sort_sublist",
    "List.sublist_insertionSort",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] {l c:List α},List.Pairwise r c → List.Sublist c l → List.Sublist c (List.insertionSort r l)",
    "\n  intro α r inst l c hp h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortSublistStablePA shift zero r l c hp h"
  ],
  [
    "sort_pair_sublist",
    "List.pair_sublist_insertionSort",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] {a b:α} {l:List α},r a b → List.Sublist [a,b] l → List.Sublist [a,b] (List.insertionSort r l)",
    "\n  intro α r inst a b l hab h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortSublistStablePA shift zero r l [a,b] (sortPairPairwise r a b hab) h"
  ],
  [
    "sort_subperm",
    "List.sublist_insertionSort'",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [Std.Antisymm r] [Std.Total r] [IsTrans α r] {l c:List α},List.Pairwise r c → List.Subperm c l → List.Sublist c (List.insertionSort r l)",
    "\n  intro α r inst anti total tr l c hp h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortSubpermStablePA shift unshift zero r l c hp h"
  ],
  [
    "sort_pair_subperm",
    "List.pair_sublist_insertionSort'",
    "∀ {α:Type u} {r:α → α → Prop} [DecidableRel r] [Std.Antisymm r] [Std.Total r] [IsTrans α r] {a b:α} {l:List α},r a b → List.Subperm [a,b] l → List.Sublist [a,b] (List.insertionSort r l)",
    "\n  intro α r inst anti total tr a b l hab h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact sortSubpermStablePA shift unshift zero r l [a,b] (sortPairPairwise r a b hab) h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-sort-stability",sharedReceipt:"list-sort-insert-core",host,cases,description:"Constructive insertion-sort erasure, ordered insertion monotonicity and stable sublist/subpermutation properties, using checked PA finite insertion positioning and native sorted index uniqueness."})
