import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_first_0",
    "List.idxOf_cons_eq",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {a b:α} (l:List α),b=a→List.idxOf a (b::l)=0",
    "\n  intro α beq lawful a b l h\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicIdxConsEqPA s unshift zero a b l h"
  ],
  [
    "basic_first_1",
    "List.idxOf_cons_ne",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {a b:α} (l:List α),b≠a→List.idxOf a (b::l)=List.idxOf a l+1",
    "\n  intro α beq lawful a b l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unique : BasicLenUnique := by\n    intro n m h g\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro law _\n    exact bad (law n m h g)\n  exact basicIdxConsNePA shift unshift zero s outside unique a b l h"
  ],
  [
    "basic_first_2",
    "List.idxOf_eq_zero_iff_eq_nil_or_head_eq",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α},∀ a:α,List.idxOf a l=0↔l=[] ∨ l.head?=some a",
    "\n  intro α beq lawful l a\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicIdxZeroIffPA s unshift zero a l"
  ],
  [
    "basic_first_3",
    "List.idxOf_eq_zero_iff_head_eq",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α},∀ (hne:l≠[]) {a:α},List.idxOf a l=0↔l.head hne=a",
    "\n  intro α beq lawful l hne a\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicIdxHeadIffPA s unshift zero a l hne"
  ],
  [
    "basic_first_4",
    "List.idxOf_get",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {a:α} {l:List α},∀ h:List.idxOf a l<l.length,l.get ⟨List.idxOf a l,h⟩=a",
    "\n  intro α beq lawful a l h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicIdxReadPA unshift zero a l h"
  ],
  [
    "basic_first_5",
    "List.getElem?_idxOf",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {a:α} {l:List α},a∈l→l.rotGetOpt (List.idxOf a l)=some a",
    "\n  intro α beq lawful a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  exact basicIdxOptPA shift unshift zero s a l h"
  ],
  [
    "basic_first_6",
    "List.idxOf_inj",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α} {x y:α},x∈l→(List.idxOf x l=List.idxOf y l↔x=y)",
    "\n  intro α beq lawful l x y h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  exact basicIdxInjPA shift unshift zero s l x y h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-first-index",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native lawful finite List search actual first-found index, verified PA minimality, existence bounds, absent sentinel length and finite shift transport; source-level exact read and index injection."})
