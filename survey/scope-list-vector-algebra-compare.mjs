import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Zip\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorSet.lean.inc')+'\n'+read('survey/ScopeListVectorAlgebra.lean.inc')
const cases=[
  [
    "prod_set",
    "List.Vector.prod_set",
    "∀ {α:Type u} {n:Nat} [Monoid α] (v:List.Vector α n) (i:Fin n) (a:α),(Peanlib.ScopeListSum.vecSet v i a).toList.prod=(Peanlib.ScopeListSum.vecTake i.val v).toList.prod*a*(Peanlib.ScopeListSum.vecDrop (i.val+1) v).toList.prod",
    "\n  intro α n inst v i a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecProdSetCF len v i a"
  ],
  [
    "sum_set",
    "List.Vector.sum_set",
    "∀ {α:Type u} {n:Nat} [AddMonoid α] (v:List.Vector α n) (i:Fin n) (a:α),(Peanlib.ScopeListSum.vecSet v i a).toList.sum=(Peanlib.ScopeListSum.vecTake i.val v).toList.sum+a+(Peanlib.ScopeListSum.vecDrop (i.val+1) v).toList.sum",
    "\n  intro α n inst v i a\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecSumSetCF len v i a"
  ],
  [
    "prod_mul_prod_eq_prod_zipWith",
    "List.Vector.prod_mul_prod_eq_prod_zipWith",
    "∀ {α:Type u} {n:Nat} [CommMonoid α] (x y:List.Vector α n),x.toList.prod*y.toList.prod=(Peanlib.ScopeListSum.vecMapTwo (·*·) x y).toList.prod",
    "\n  intro α n inst x y\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecProdZipCF len x y"
  ],
  [
    "sum_add_sum_eq_sum_zipWith",
    "List.Vector.sum_add_sum_eq_sum_zipWith",
    "∀ {α:Type u} {n:Nat} [AddCommMonoid α] (x y:List.Vector α n),x.toList.sum+y.toList.sum=(Peanlib.ScopeListSum.vecMapTwo (·+·) x y).toList.sum",
    "\n  intro α n inst x y\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecSumZipCF len x y"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-algebra",sharedReceipt:"list-vector-indexes",host,cases,description:"Native finite vector fold/product and sum split at checked PA index, and synchronized zip multiplication/addition using only supplied monoid laws."})
