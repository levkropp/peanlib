import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckFirstReturn.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckDenest.lean.inc')+'\n'+read('survey/ScopeDyckParts.lean.inc')+'\n'+read('survey/ScopeDyckOrder.lean.inc')
const cases=[
  [
    "monotone",
    "DyckWord.monotone_semilength",
    "∀ {p q:DyckWord}, Peanlib.ScopeListSum.cleanDyckLe p q→p.semilength≤q.semilength",
    "\n  intro p q h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off rest\n  apply rest\n  intro bounds path\n  exact bad (dyckMonotoneValue app len head last off bounds path p q h)"
  ],
  [
    "strictmono",
    "DyckWord.strictMono_semilength",
    "∀ {p q:DyckWord}, Peanlib.ScopeListSum.cleanDyckLt p q→p.semilength<q.semilength",
    "\n  intro p q h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off rest\n  apply rest\n  intro bounds path\n  exact bad (dyckStrictMonoValue app len head last off bounds path p q h)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_order",cohort:"dyck-order",host,cases,description:"PA induction over an arbitrary coded finite descending semilength path, using complete first-level part bounds and native finite paths of inside/outside transformations."})
