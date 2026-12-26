import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicChoose.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_choose_0",
    "List.choose_spec",
    "∀ {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a),basicChooseCF p l h∈l ∧ p (basicChooseCF p l h)",
    "\n  intro α p inst l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicChooseSpecPA shift unshift zero p l h"
  ],
  [
    "basic_choose_1",
    "List.choose_mem",
    "∀ {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a),basicChooseCF p l h∈l",
    "\n  intro α p inst l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicChooseSpecPA shift unshift zero p l h).1"
  ],
  [
    "basic_choose_2",
    "List.choose_property",
    "∀ {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a),p (basicChooseCF p l h)",
    "\n  intro α p inst l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicChooseSpecPA shift unshift zero p l h).2"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-choose",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native actual finite decidable List.choose kernel-defeq proof-irrelevant recursive selector, with PA checked chosen finite index witness, original membership and predicate property."})
