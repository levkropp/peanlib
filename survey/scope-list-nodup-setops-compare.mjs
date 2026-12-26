import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Nodup\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListNodupIndex.lean.inc')+'\n'+read('survey/ScopeListNodupAppendMap.lean.inc')+'\n'+read('survey/ScopeListNodupTransform.lean.inc')+'\n'+read('survey/ScopeListNodupSetOps.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "nodup_setops_0",
    "List.Nodup.insert",
    "∀ {α:Type u} {l:List α} {a:α} [BEq α] [LawfulBEq α],l.Nodup→(l.insert a).Nodup",
    "\n  intro α l a beq lawful h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupInsertPA shift unshift zero a l h"
  ],
  [
    "nodup_setops_1",
    "List.Nodup.union",
    "∀ {α:Type u} {t:List α} [BEq α] [LawfulBEq α] (l:List α),t.Nodup→(l.union t).Nodup",
    "\n  intro α t beq lawful l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupUnionPA shift unshift zero l t h"
  ],
  [
    "nodup_setops_2",
    "List.Nodup.inter",
    "∀ {α:Type u} {l:List α} [BEq α] (t:List α),l.Nodup→(l.inter t).Nodup",
    "\n  intro α l beq t h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupFilterPA shift unshift zero (fun x=>List.elem x t) l h"
  ],
  [
    "nodup_setops_3",
    "List.get_idxOf",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α},l.Nodup→∀ i:Fin l.length,List.idxOf (l.get i) l=i.val",
    "\n  intro α beq lawful l h i\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupIdxOfPA shift unshift zero l h i"
  ],
  [
    "nodup_setops_4",
    "List.Nodup.sdiff_eq_filter",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l t:List α},l.Nodup→l.diff t=l.filter (fun x=>nodupNotMemBoolCF x t)",
    "\n  intro α beq lawful l t h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupDiffFilterExactPA shift unshift zero l t h"
  ],
  [
    "nodup_setops_5",
    "List.Nodup.diff_eq_filter",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l t:List α},l.Nodup→l.diff t=l.filter (fun x=>nodupNotMemBoolCF x t)",
    "\n  intro α beq lawful l t h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupDiffFilterExactPA shift unshift zero l t h"
  ],
  [
    "nodup_setops_6",
    "List.Nodup.mem_sdiff_iff",
    "∀ {α:Type u} {l t:List α} {a:α} [BEq α] [LawfulBEq α],l.Nodup→(a∈l.diff t↔a∈l ∧ a∉t)",
    "\n  intro α l t a beq lawful h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupDiffMemPA shift unshift zero l t a h"
  ],
  [
    "nodup_setops_7",
    "List.Nodup.mem_diff_iff",
    "∀ {α:Type u} {l t:List α} {a:α} [BEq α] [LawfulBEq α],l.Nodup→(a∈l.diff t↔a∈l ∧ a∉t)",
    "\n  intro α l t a beq lawful h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupDiffMemPA shift unshift zero l t a h"
  ],
  [
    "nodup_setops_8",
    "List.Nodup.take_eq_filter_mem",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α} {n:Nat},l.Nodup→l.take n=l.filter (fun a=>List.elem a (l.take n))",
    "\n  intro α beq lawful l n h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupTakeFilterPA shift unshift zero l n h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-nodup-setops",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native finite set-like list insertion/union/intersection, exact first occurrence index, difference filtering and prefix selection under no duplicate and lawful equality, with verified PA finite index transport."})
