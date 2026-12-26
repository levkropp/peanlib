import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorSet.lean.inc')+'\n'+read('survey/ScopeListVectorAlgebra.lean.inc')+'\n'+read('survey/ScopeListVectorAlgebraCancel.lean.inc')+'\n'+read('survey/ScopeListVectorTraverse.lean.inc')+'\n'+read('survey/ScopeListVectorTraverseLaws.lean.inc')
const cases=[
  [
    "prod_set_inverse",
    "List.Vector.prod_set'",
    "∀ {α:Type u} {n:Nat} [g:CommGroup α] (v:List.Vector α n) (i:Fin n) (a:α),Peanlib.ScopeListSum.vecProdWith (Peanlib.ScopeListSum.vecCommMonoid g) (Peanlib.ScopeListSum.vecSet v i a).toList=Peanlib.ScopeListSum.vecMulWith (Peanlib.ScopeListSum.vecCommMonoid g) (Peanlib.ScopeListSum.vecMulWith (Peanlib.ScopeListSum.vecCommMonoid g) (Peanlib.ScopeListSum.vecProdWith (Peanlib.ScopeListSum.vecCommMonoid g) v.toList) (Peanlib.ScopeListSum.vecGroupInv g (v.get i))) a",
    "\n  intro α n g v i a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecProdSetInvCF g len v i a"
  ],
  [
    "sum_set_negative",
    "List.Vector.sum_set'",
    "∀ {α:Type u} {n:Nat} [g:AddCommGroup α] (v:List.Vector α n) (i:Fin n) (a:α),Peanlib.ScopeListSum.vecSumWith (Peanlib.ScopeListSum.vecAddCommMonoid g) (Peanlib.ScopeListSum.vecSet v i a).toList=Peanlib.ScopeListSum.vecAddWith (Peanlib.ScopeListSum.vecAddCommMonoid g) (Peanlib.ScopeListSum.vecAddWith (Peanlib.ScopeListSum.vecAddCommMonoid g) (Peanlib.ScopeListSum.vecSumWith (Peanlib.ScopeListSum.vecAddCommMonoid g) v.toList) (Peanlib.ScopeListSum.vecGroupNeg g (v.get i))) a",
    "\n  intro α n g v i a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecSumSetNegCF g len v i a"
  ],
  [
    "naturality",
    "List.Vector.naturality",
    "∀ {n:Nat} {F G:Type u→Type u} [Applicative F] [Applicative G] [LawfulApplicative G] [LawfulApplicative F] (η:ApplicativeTransformation F G) {α β:Type u} (f:α→F β) (x:List.Vector α n),η.app _ (List.Vector.traverse f x)=List.Vector.traverse (fun x=>η.app _ (f x)) x",
    "\n  intro n F G instF instG lawG lawF η α β f x\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecTraverseNatCF len outside zero η f x"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-cancel-natural",sharedReceipt:"list-vector-indexes",host,cases,description:"Actual PA checked vector index split and cancellation via explicit clean group parent operation projections; native applicative naturality by finite vector traversal."})
