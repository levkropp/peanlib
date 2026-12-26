import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')
const cases=[
  [
    "add",
    "DyckWord.semilength_add",
    "∀ {p q:DyckWord}, (Peanlib.ScopeListSum.cleanDyckAdd p q).semilength=p.semilength+q.semilength",
    "\n  intro p q\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app claim\n  exact bad (dyckAddSemiValue app claim p q)"
  ],
  [
    "nest",
    "DyckWord.semilength_nest",
    "∀ {p:DyckWord}, (Peanlib.ScopeListSum.cleanDyckNest p).semilength=p.semilength+1",
    "\n  intro p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app claim\n  exact bad (dyckNestSemiValue app claim p)"
  ],
  [
    "nest_nonzero",
    "DyckWord.nest_ne_zero",
    "∀ {p:DyckWord}, Peanlib.ScopeListSum.cleanDyckNest p≠Peanlib.ScopeListSum.cleanDyckZero",
    "\n  intro p h\n  apply Replay.exportedNegative\n  intro app claim\n  exact dyckNestNeZeroValue app claim p h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_head_tail_sum",cohort:"dyck-record",host,cases,description:"PA synchronized offset accumulation for arbitrary finite binary-step lists, realized by actual List.countP.go append/scan computation and clean Dyck record constructors."})
