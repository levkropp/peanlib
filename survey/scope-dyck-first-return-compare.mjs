import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckFirstReturn.lean.inc')
const cases=[
  [
    "zero",
    "DyckWord.firstReturn_zero",
    "Peanlib.ScopeListSum.cleanDyckZero.firstReturn=0",
    "\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro lt rest\n  apply rest\n  intro hit before\n  exact bad (dyckReturnZeroValue zero)"
  ],
  [
    "pos",
    "DyckWord.firstReturn_pos",
    "∀ {p:DyckWord}, p≠Peanlib.ScopeListSum.cleanDyckZero → 0<p.firstReturn",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro lt rest\n  apply rest\n  intro hit before\n  exact bad (dyckReturnPosValue app pos p h)"
  ],
  [
    "lt",
    "DyckWord.firstReturn_lt_length",
    "∀ {p:DyckWord}, p≠Peanlib.ScopeListSum.cleanDyckZero → p.firstReturn<p.toList.length",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro lt rest\n  apply rest\n  intro hit before\n  exact bad (dyckReturnLtValue app lt p h)"
  ],
  [
    "hit",
    "DyckWord.count_take_firstReturn_add_one",
    "∀ {p:DyckWord}, p≠Peanlib.ScopeListSum.cleanDyckZero → Peanlib.ScopeListSum.dyckUp p.toList (p.firstReturn+1)=Peanlib.ScopeListSum.dyckDown p.toList (p.firstReturn+1)",
    "\n  intro p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro lt rest\n  apply rest\n  intro hit before\n  exact bad (dyckReturnHitValue app lt hit p h)"
  ],
  [
    "before",
    "DyckWord.count_D_lt_count_U_of_lt_firstReturn",
    "∀ {p:DyckWord} {i:Nat}, i<p.firstReturn → Peanlib.ScopeListSum.dyckDown p.toList (i+1)<Peanlib.ScopeListSum.dyckUp p.toList (i+1)",
    "\n  intro p i h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro zero rest\n  apply rest\n  intro pos rest\n  apply rest\n  intro lt rest\n  apply rest\n  intro hit before\n  exact bad (dyckReturnBeforeValue app before p i h)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_first_return",cohort:"dyck-first-return",host,cases,description:"PA bounded first-match search over Dyck prefix beta cells with nonempty, strict positivity and terminal-balance guarantees."})
