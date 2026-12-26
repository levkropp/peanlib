import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorSet.lean.inc')
const cases=[
  [
    "get_set_same",
    "List.Vector.get_set_same",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Fin n) (a:α),(Peanlib.ScopeListSum.vecSet v i a).get i=a",
    "\n  intro α n v i a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecSetSame len v i a"
  ],
  [
    "get_set_of_ne",
    "List.Vector.get_set_of_ne",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α n} {i j:Fin n},i≠j→∀ (a:α),(Peanlib.ScopeListSum.vecSet v i a).get j=v.get j",
    "\n  intro α n v i j h a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecSetOther len v i j h a"
  ],
  [
    "get_set_eq_if",
    "List.Vector.get_set_eq_if",
    "∀ {α:Type u} {n:Nat} {v:List.Vector α n} {i j:Fin n} (a:α),(Peanlib.ScopeListSum.vecSet v i a).get j=@ite α (i=j) (Peanlib.ScopeListSum.vecFinDecide i j) a (v.get j)",
    "\n  intro α n v i j a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecSetIf len v i j a"
  ],
  [
    "toList_set",
    "List.Vector.toList_set",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Fin n) (a:α),(Peanlib.ScopeListSum.vecSet v i a).toList=v.toList.set i.val a",
    "\n  intro α n v i a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecSetListPA len outside v i a"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-set",sharedReceipt:"list-vector-indexes",host,cases,description:"PA finite index domain / actual checked index lookup and point replacement on native vectors, full universe-polymorphic Mathlib source types."})
