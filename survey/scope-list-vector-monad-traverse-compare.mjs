import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorMonad.lean.inc')+'\n'+read('survey/ScopeListVectorTraverse.lean.inc')
const cases=[
  [
    "mOfFn_pure",
    "List.Vector.mOfFn_pure",
    "∀ {m:Type u→Type v} [Monad m] [LawfulMonad m] {α:Type u} {n:Nat} (f:Fin n→α),Peanlib.ScopeListSum.vecMOfFn (m:=m) (fun i=>pure (f i))=pure (Peanlib.ScopeListSum.vecOfFn f)",
    "\n  intro m inst lawful α n f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMOfFnPure outside shift unshift zero n f"
  ],
  [
    "mmap_nil",
    "List.Vector.mmap_nil",
    "∀ {m:Type u→Type v} [Monad m] {α:Type w} {β:Type u} (f:α→m β),Peanlib.ScopeListSum.vecMmap f List.Vector.nil=pure List.Vector.nil",
    "\n  intro m inst α β f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMmapZero outside f List.Vector.nil"
  ],
  [
    "mmap_cons",
    "List.Vector.mmap_cons",
    "∀ {m:Type u→Type v} [Monad m] {α:Type w} {β:Type u} (f:α→m β) (a:α) {n:Nat} (v:List.Vector α n),Peanlib.ScopeListSum.vecMmap f (List.Vector.cons a v)=(do let h←f a;let t←Peanlib.ScopeListSum.vecMmap f v;pure (List.Vector.cons h t))",
    "\n  intro m inst α β f a n v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMmapCons outside shift zero f a v"
  ],
  [
    "traverse_def",
    "List.Vector.traverse_def",
    "∀ {n:Nat} {F:Type u→Type u} [Applicative F] {α β:Type u} (f:α→F β) (x:α) (xs:List.Vector α n),List.Vector.traverse f (List.Vector.cons x xs)=List.Vector.cons <$> f x <*> List.Vector.traverse f xs",
    "\n  intro n F inst α β f x xs\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecTraverseConsCF len f x xs"
  ],
  [
    "id_traverse",
    "List.Vector.id_traverse",
    "∀ {n:Nat} {α:Type u} (x:List.Vector α n),List.Vector.traverse (F:=Id) pure x=pure x",
    "\n  intro n α x\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecTraverseIdCF len outside zero x"
  ],
  [
    "traverse_eq_map_id",
    "List.Vector.traverse_eq_map_id",
    "∀ {n:Nat} {α β:Type u} (f:α→β) (x:List.Vector α n),List.Vector.traverse (F:=Id) (fun x=>pure (f x)) x=pure (Peanlib.ScopeListSum.vecMap f x)",
    "\n  intro n α β f x\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecTraverseMapCF len outside shift unshift zero f x"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-monad-traverse",sharedReceipt:"list-vector-indexes",host,cases,description:"Actual native finite vector monadic tabulation/map and applicative traverse cons/identity/map laws, with PA checked length, head/tail and finite index correspondence."})
