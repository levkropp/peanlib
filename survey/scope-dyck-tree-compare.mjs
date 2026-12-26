import {groupedCohort} from './scope-grouped-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Enumerative.DyckWord\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDyckWord.lean.inc')+'\n'+read('survey/ScopeDyckFirstReturn.lean.inc')+'\n'+read('survey/ScopeDyckRecord.lean.inc')+'\n'+read('survey/ScopeDyckNested.lean.inc')+'\n'+read('survey/ScopeDyckDenest.lean.inc')+'\n'+read('survey/ScopeDyckShift.lean.inc')+'\n'+read('survey/ScopeDyckFirstUnique.lean.inc')+'\n'+read('survey/ScopeDyckParts.lean.inc')+'\n'+read('survey/ScopeDyckPartsTransform.lean.inc')+'\n'+read('survey/ScopeDyckTree.lean.inc')+'\n'+read('survey/ScopeDyckTreeMeasure.lean.inc')
const cases=[
  [
    "of_to",
    "DyckWord.ofTree_toTree",
    "∀ p:DyckWord,Peanlib.ScopeListSum.cleanDyckOfTree (Peanlib.ScopeListSum.cleanDyckToTree p)=p",
    "\n  intro p\n  let : Decidable (cleanDyckOfTree (cleanDyckToTree p)=p) := dyckEqDec _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro retzero rest\n  apply rest\n  intro retpos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro shift measure\n  exact bad (dyckOfToValue app head last off bounds p)"
  ],
  [
    "to_of",
    "DyckWord.toTree_ofTree",
    "∀ t:BinaryTree Unit,Peanlib.ScopeListSum.cleanDyckToTree (Peanlib.ScopeListSum.cleanDyckOfTree t)=t",
    "\n  intro t\n  let : Decidable (cleanDyckToTree (cleanDyckOfTree t)=t) := dyckTreeDecEq _ _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro retzero rest\n  apply rest\n  intro retpos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro shift measure\n  exact bad (dyckToOfValue app ll hh bb uniq shift t)"
  ],
  [
    "num_nodes",
    "DyckWord.numNodes_toTree",
    "∀ p:DyckWord,(Peanlib.ScopeListSum.cleanDyckToTree p).numNodes=p.semilength",
    "\n  intro p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro len rest\n  apply rest\n  intro eqc rest\n  apply rest\n  intro head rest\n  apply rest\n  intro last rest\n  apply rest\n  intro bit rest\n  apply rest\n  intro off rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro retzero rest\n  apply rest\n  intro retpos rest\n  apply rest\n  intro ll rest\n  apply rest\n  intro hh rest\n  apply rest\n  intro bb rest\n  apply rest\n  intro uniq rest\n  apply rest\n  intro shift measure\n  exact bad (dyckNumNodesValue app head last off bounds measure p)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_dyck_tree",cohort:"dyck-tree",host,cases,description:"PA binary-tree postorder beta tables with backward child edges and strong induction on both natural node-count measures; full finite bracket/part decomposition and first-match/shift inverse for both tree directions; actual native well-founded computation unfolds without extensionality."})
