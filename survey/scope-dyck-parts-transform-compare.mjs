import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckFirstReturn.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckDenest.lean.inc')+'\n'+read('survey/ScopeDyckShift.lean.inc')+'\n'+read('survey/ScopeDyckFirstUnique.lean.inc')+'\n'+read('survey/ScopeDyckParts.lean.inc')+'\n'+read('survey/ScopeDyckPartsTransform.lean.inc')
const cases=[
  [
    "inside_add",
    "DyckWord.insidePart_add",
    "∀ {p q:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero→Peanlib.ScopeListSum.cleanDyckInside (Peanlib.ScopeListSum.cleanDyckAdd p q)=Peanlib.ScopeListSum.cleanDyckInside p",
    "\n  intro p q h\n  let : Decidable (cleanDyckInside (cleanDyckAdd p q)=cleanDyckInside p) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq shift\n  exact bad (dyckInsideAddValue app ll hh bb uniq p q h)"
  ],
  [
    "outside_add",
    "DyckWord.outsidePart_add",
    "∀ {p q:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero→Peanlib.ScopeListSum.cleanDyckOutside (Peanlib.ScopeListSum.cleanDyckAdd p q)=Peanlib.ScopeListSum.cleanDyckAdd (Peanlib.ScopeListSum.cleanDyckOutside p) q",
    "\n  intro p q h\n  let : Decidable (cleanDyckOutside (cleanDyckAdd p q)=cleanDyckAdd (cleanDyckOutside p) q) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq shift\n  exact bad (dyckOutsideAddValue app ll hh bb uniq p q h)"
  ],
  [
    "inside_nest",
    "DyckWord.insidePart_nest",
    "∀ {p:DyckWord},Peanlib.ScopeListSum.cleanDyckInside (Peanlib.ScopeListSum.cleanDyckNest p)=p",
    "\n  intro p\n  let : Decidable (cleanDyckInside (cleanDyckNest p)=p) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq shift\n  exact bad (dyckInsideNestValue app uniq shift p)"
  ],
  [
    "outside_nest",
    "DyckWord.outsidePart_nest",
    "∀ {p:DyckWord},Peanlib.ScopeListSum.cleanDyckOutside (Peanlib.ScopeListSum.cleanDyckNest p)=Peanlib.ScopeListSum.cleanDyckZero",
    "\n  intro p\n  let : Decidable (cleanDyckOutside (cleanDyckNest p)=cleanDyckZero) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq shift\n  exact bad (dyckOutsideNestValue app uniq p)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_parts_transform",cohort:"dyck-parts-transform",host,cases,description:"PA first matching prefix search uniqueness and finite nested bit shift inverse, with exact native inside/outside behavior under concatenation and nesting."})
