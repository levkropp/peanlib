import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicEndRead.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_end_0",
    "List.get_length_sub_one",
    "∀ {α:Type u} {l:List α},∀ h:l.length-1<l.length,l.get ⟨l.length-1,h⟩=l.getLast (basicLastNeCF l h)",
    "\n  intro α l h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLastReadPA unshift l h"
  ],
  [
    "basic_end_1",
    "List.head_eq_getElem_zero",
    "∀ {α:Type u} {l:List α},∀ h:l≠[],l.head h=l.get ⟨0,basicNonemptyLenCF l h⟩",
    "\n  intro α l h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicHeadReadPA zero l h"
  ],
  [
    "basic_end_2",
    "List.getElem_set_of_ne",
    "∀ {α:Type u} {l:List α} {i j:Nat},i≠j→∀ (a:α) (hj:j<(l.set i a).length),(l.set i a).get ⟨j,hj⟩=l.get ⟨j,basicSetLengthCF l i a ▸ hj⟩",
    "\n  intro α l i j ne a hj\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicSetReadPA unshift l i j ne a hj"
  ],
  [
    "basic_end_3",
    "List.get_attach",
    "∀ {α:Type u} (l:List α) (i:Fin l.attach.length),(l.attach.get i).val=l.get ⟨i.val,basicAttachLenCF l ▸ i.isLt⟩",
    "\n  intro α l i\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicAttachReadPA unshift l i"
  ],
  [
    "basic_end_4",
    "List.getLast_singleton'",
    "∀ {α:Type u} (a:α),([a]:List α).getLast (fun h=>nomatch h)=a",
    "\n  intro α a\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicLastReadPA unshift [a] ((nLtIff _ _).mp (zero 0))).symm"
  ],
  [
    "basic_end_5",
    "List.getLast_congr",
    "∀ {α:Type u} {l t:List α} (hl:l≠[]) (ht:t≠[]),l=t→l.getLast hl=t.getLast ht",
    "\n  intro α l t hl ht e\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  cases e\n  exact (basicLastReadPA unshift l (basicLastBoundCF l hl)).symm.trans (basicLastReadPA unshift l (basicLastBoundCF l ht))"
  ],
  [
    "basic_end_6",
    "List.getLast?_eq_getLast_of_ne_nil",
    "∀ {α:Type u} {l:List α},∀ h:l≠[],l.getLast?=some (l.getLast h)",
    "\n  intro α l h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLastOptExactPA unshift l h"
  ],
  [
    "basic_end_7",
    "List.mem_getLast?_eq_getLast",
    "∀ {α:Type u} {l:List α} {a:α},a∈l.getLast?→∃ hn:l≠[],a=l.getLast hn",
    "\n  intro α l a h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicLastOptMemPA shift unshift zero l a h"
  ],
  [
    "basic_end_8",
    "List.mem_getLast?_cons",
    "∀ {α:Type u} {x y:α} {l:List α},x∈l.getLast?→x∈(y::l).getLast?",
    "\n  intro α x y l h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLastOptConsPA unshift l x y h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-end-read",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native List terminal/head finite read, off-index set unchanged, indexed subtype attachment, optional last-element membership through checked PA finite index and successor transport."})
