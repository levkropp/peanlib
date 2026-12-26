import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckFirstReturn.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckDenest.lean.inc')+'\n'+read('survey/ScopeDyckParts.lean.inc')
const cases=[
  [
    "inside_zero",
    "DyckWord.insidePart_zero",
    "Peanlib.ScopeListSum.cleanDyckInside Peanlib.ScopeListSum.cleanDyckZero=Peanlib.ScopeListSum.cleanDyckZero",
    "\n  let : Decidable (cleanDyckInside cleanDyckZero=cleanDyckZero) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off bounds\n  exact bad (dyckInsideZeroValue app len)"
  ],
  [
    "outside_zero",
    "DyckWord.outsidePart_zero",
    "Peanlib.ScopeListSum.cleanDyckOutside Peanlib.ScopeListSum.cleanDyckZero=Peanlib.ScopeListSum.cleanDyckZero",
    "\n  let : Decidable (cleanDyckOutside cleanDyckZero=cleanDyckZero) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off bounds\n  exact bad (dyckOutsideZeroValue app len)"
  ],
  [
    "decompose",
    "DyckWord.nest_insidePart_add_outsidePart",
    "∀ {p:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero→Peanlib.ScopeListSum.cleanDyckAdd (Peanlib.ScopeListSum.cleanDyckNest (Peanlib.ScopeListSum.cleanDyckInside p)) (Peanlib.ScopeListSum.cleanDyckOutside p)=p",
    "\n  intro p h\n  let : Decidable (cleanDyckAdd (cleanDyckNest (cleanDyckInside p)) (cleanDyckOutside p)=p) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off bounds\n  exact bad (dyckPartDecompositionValue app head last p h)"
  ],
  [
    "semilen_sum",
    "DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one",
    "∀ {p:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero→(Peanlib.ScopeListSum.cleanDyckInside p).semilength+(Peanlib.ScopeListSum.cleanDyckOutside p).semilength+1=p.semilength",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off bounds\n  exact bad (dyckPartSemiValue app head last off p h)"
  ],
  [
    "inside_lt",
    "DyckWord.semilength_insidePart_lt",
    "∀ {p:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero→(Peanlib.ScopeListSum.cleanDyckInside p).semilength<p.semilength",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off bounds\n  exact bad ((dyckPartBoundValues app head last off bounds p h).1)"
  ],
  [
    "outside_lt",
    "DyckWord.semilength_outsidePart_lt",
    "∀ {p:DyckWord},p≠Peanlib.ScopeListSum.cleanDyckZero→(Peanlib.ScopeListSum.cleanDyckOutside p).semilength<p.semilength",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off bounds\n  exact bad ((dyckPartBoundValues app head last off bounds p h).2)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_parts",cohort:"dyck-parts",host,cases,description:"PA balanced prefix binary tables, first/last constraints, synchronized offset sum and strict arithmetic subpart bounds; native full constructive inside/outside record decomposition."})
