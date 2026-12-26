import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Nodup\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListNodupIndex.lean.inc')+'\n'+read('survey/ScopeListNodupAppendMap.lean.inc')+'\n'+read('survey/ScopeListNodupTransform.lean.inc')+'\n'+read('survey/ScopeListNodupSetOps.lean.inc')+'\n'+read('survey/ScopeListNodupTailReverse.lean.inc')+'\n'+read('survey/ScopeListNodupUpdate.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "nodup_last_0",
    "List.nodup_tail_reverse",
    "∀ {α:Type u} (l:List α),l.rotGetOpt 0=l.getLast?→(l.reverse.tail.Nodup↔l.tail.Nodup)",
    "\n  intro α l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupTailReversePA shift unshift zero l h"
  ],
  [
    "nodup_last_1",
    "List.Nodup.map_update",
    "∀ {α:Type u} {β:Type v} [DecidableEq α] {l:List α},l.Nodup→∀ (f:α→β) (x:α) (y:β),l.map (Function.update f x y)=nodupUpdateViewCF l f x y",
    "\n  intro α β inst l h f x y\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupMapUpdatePA shift unshift zero l h f x y"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-nodup-last",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native finite endpoint/tail reverse law and functional point update at actual first-occurrence index for no-duplicate lists, with PA checked shift and witness transports."})
