import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')
const cases=[
  [
    "strict_nest",
    "DyckWord.IsNested.nest",
    "∀ {p:DyckWord}, Peanlib.ScopeListSum.cleanDyckNested (Peanlib.ScopeListSum.cleanDyckNest p)",
    "\n  intro p\n  constructor\n  · intro h\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro off law\n    exact (dyckNestedValue app off law p).1 h\n  · intro i hi hL\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro off law\n    exact bad ((dyckNestedValue app off law p).2 hi hL)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_nested",cohort:"dyck-nested",host,cases,description:"PA prefix count cells and strict successor bound for an outer matched bracket; stock constructive nominal DyckWord record."})
