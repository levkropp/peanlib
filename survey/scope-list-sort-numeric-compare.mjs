import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Sort\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorInsert.lean.inc')+'\n'+read('survey/ScopeListSortInsert.lean.inc')+'\n'+read('survey/ScopeListSortNumeric.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "range_lt",
    "List.sortedLT_range",
    "∀ n:Nat,∀ i j:Fin (List.range n).length,i.val<j.val → (List.range n).get i<(List.range n).get j",
    "\n  intro n\n  have law : SortNumericLT := by\n    intro a d i j hd h bad\n    apply Replay.exportedNegative\n    intro _ law\n    exact law a d i j hd h bad\n  exact sortRangeLTPA law n"
  ],
  [
    "range_prime_lt",
    "List.sortedLT_range'",
    "∀ (a b:Nat) {s:Nat},s≠0 → ∀ i j:Fin (List.range' a b s).length,i.val<j.val → (List.range' a b s).get i<(List.range' a b s).get j",
    "\n  intro a b s hs\n  have law : SortNumericLT := by\n    intro a d i j hd h bad\n    apply Replay.exportedNegative\n    intro _ law\n    exact law a d i j hd h bad\n  exact sortRangePrimeLTPA law a b s hs"
  ],
  [
    "range_prime_le",
    "List.sortedLE_range'",
    "∀ (a b s:Nat) (i j:Fin (List.range' a b s).length),i.val≤j.val → (List.range' a b s).get i≤(List.range' a b s).get j",
    "\n  intro a b s\n  have law : SortNumericLE := by\n    intro a d i j h bad\n    apply Replay.exportedNegative\n    intro law _\n    exact law a d i j h bad\n  exact sortRangePrimeLEPA law a b s"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_numeric",cohort:"list-sort-numeric",host,cases,description:"PA verifies strict and nonstrict arithmetic progression monotonicity, transported by exact native List.range/range' index value graphs to original sorted source propositions."})
