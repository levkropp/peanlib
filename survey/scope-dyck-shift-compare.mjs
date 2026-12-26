import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckDenest.lean.inc')+'\n'+read('survey/ScopeDyckShift.lean.inc')
const cases=[
  [
    "denest_nest",
    "DyckWord.denest_nest",
    "∀ (p:DyckWord), Peanlib.ScopeListSum.dyckDenestNest p=p",
    "\n  intro p\n  let : Decidable (dyckDenestNest p=p) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app law\n  exact bad (dyckDenestNestValue app law p)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_shift",cohort:"dyck-shift",host,cases,description:"PA three coded finite bit tables, two equal shifts into the common nested word, beta-cell uniqueness and native finite-list extensionality; clean nominal denest(nest(p)) inverse."})
