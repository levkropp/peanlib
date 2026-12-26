import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckDenest.lean.inc')
const cases=[
  [
    "concat",
    "DyckWord.cons_tail_dropLast_concat",
    "∀ {p:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero → DyckStep.U::(p.toList.dropLast.tail++[DyckStep.D])=p.toList",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckDecomposeValue app head last p h)"
  ],
  [
    "nest_denest",
    "DyckWord.nest_denest",
    "∀ (p:DyckWord) (hn:Peanlib.ScopeListSum.cleanDyckNested p), Peanlib.ScopeListSum.cleanDyckNest (Peanlib.ScopeListSum.cleanDyckDenest p hn)=p",
    "\n  intro p hn\n  let : Decidable (cleanDyckNest (cleanDyckDenest p hn)=p) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro length rest\n  apply rest\n  intro equal rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last bit\n  exact bad (dyckNestDenestValue app head last p hn)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_word",cohort:"dyck-denest",host,cases,description:"PA first and last bit constraints of balanced prefix beta cells, interpreted as stock native head/last-bracket decomposition and inverse nesting of the clean nominal DyckWord."})
