import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckFirstReturn.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckFirstUnique.lean.inc')
const cases=[
  [
    "return_add",
    "DyckWord.firstReturn_add",
    "∀ {p q:DyckWord}, (Peanlib.ScopeListSum.cleanDyckAdd p q).firstReturn=if p=Peanlib.ScopeListSum.cleanDyckZero then q.firstReturn else p.firstReturn",
    "\n  intro p q\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb uniq\n  exact bad (dyckFirstAddValue app ll hh bb uniq p q)"
  ],
  [
    "return_nest",
    "DyckWord.firstReturn_nest",
    "∀ {p:DyckWord}, (Peanlib.ScopeListSum.cleanDyckNest p).firstReturn=p.toList.length+1",
    "\n  intro p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb uniq\n  exact bad (dyckFirstNestValue app uniq p)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_first_unique",cohort:"dyck-first-unique",host,cases,description:"PA uniqueness of a first matching prefix among bounded balanced-bit beta cell tables, with actual direct concatenation and nesting predicate correspondences."})
