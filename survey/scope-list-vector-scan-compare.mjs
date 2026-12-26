import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorScan.lean.inc')
const cases=[
  [
    "scanl_nil",
    "List.Vector.scanl_nil",
    "∀ {α:Type u} {β:Type v} (f:β→α→β) (b:β),Peanlib.ScopeListSum.vecScanl f b List.Vector.nil=List.Vector.cons b List.Vector.nil",
    "\n  intro α β f b\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecScanNil outside f b"
  ],
  [
    "scanl_cons",
    "List.Vector.scanl_cons",
    "∀ {α:Type u} {n:Nat} {β:Type v} (f:β→α→β) (b:β) (v:List.Vector α n) (x:α),Peanlib.ScopeListSum.vecScanl f b (List.Vector.cons x v)=List.Vector.cons b (Peanlib.ScopeListSum.vecScanl f (f b x) v)",
    "\n  intro α n β f b v x\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecScanCons outside f b v x"
  ],
  [
    "scanl_val",
    "List.Vector.scanl_val",
    "∀ {α:Type u} {n:Nat} {β:Type v} (f:β→α→β) (b:β) {v:List.Vector α n},(Peanlib.ScopeListSum.vecScanl f b v).val=List.scanl f b v.val",
    "\n  intro α n β f b v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecScanListPA len outside f b v"
  ],
  [
    "toList_scanl",
    "List.Vector.toList_scanl",
    "∀ {α:Type u} {n:Nat} {β:Type v} (f:β→α→β) (b:β) (v:List.Vector α n),(Peanlib.ScopeListSum.vecScanl f b v).toList=List.scanl f b v.toList",
    "\n  intro α n β f b v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecScanListPA len outside f b v"
  ],
  [
    "scanl_head",
    "List.Vector.scanl_head",
    "∀ {α:Type u} {n:Nat} {β:Type v} (f:β→α→β) (b:β) (v:List.Vector α n),(Peanlib.ScopeListSum.vecScanl f b v).head=b",
    "\n  intro α n β f b v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecScanHead len zero f b v"
  ],
  [
    "scanl_singleton",
    "List.Vector.scanl_singleton",
    "∀ {α:Type u} {β:Type v} (f:β→α→β) (b:β) (v:List.Vector α 1),Peanlib.ScopeListSum.vecScanl f b v=List.Vector.cons b (List.Vector.cons (f b v.head) List.Vector.nil)",
    "\n  intro α β f b v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecScanSingleton outside zero f b v"
  ],
  [
    "scanl_get",
    "List.Vector.scanl_get",
    "∀ {α:Type u} {n:Nat} {β:Type v} (f:β→α→β) (b:β) (v:List.Vector α n) (i:Fin n),(Peanlib.ScopeListSum.vecScanl f b v).get i.succ=f ((Peanlib.ScopeListSum.vecScanl f b v).get i.castSucc) (v.get i)",
    "\n  intro α n β f b v i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have left : VecAppendLeft := by\n    intro n m i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro left _\n    exact left n m i h bad\n  exact vecScanGet len shift left f b v i"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-scan",sharedReceipt:"list-vector-indexes",host,cases,description:"PA finite successor/append index bounds for actual left accumulator scan and native recursive transition correspondence, including private stock tail-recursion accumulator invariant and exact original native vector propositions."})
