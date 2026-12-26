import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.Matrix.Reflection\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeMatrixDotFinite.lean.inc')+'\n'+read('survey/ScopeMatrixReflectionFinite.lean.inc')+'\nuniverse u v w z\nopen Peanlib.MatrixDotFinite Peanlib.FinTupleCons Peanlib.MatrixReflectionFinite\n'

const c=(source,type,proof)=>['matrix_dot_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'

const cases=[
c('FinVec.sum_eq',`∀ {α:Type u} [AddCommMonoid α] {n:Nat} (f:Fin n→α),finSumCF f=finiteSumCF f`,`intro α inst n f
exact finSumNativePA ${R} n f`),
c('FinVec.prod_eq',`∀ {α:Type u} [CommMonoid α] {n:Nat} (f:Fin n→α),finProdCF f=finiteProdCF f`,`intro α inst n f
exact finProdNativePA ${R} n f`),
c('Matrix.dotProductᵣ_eq',`∀ {α:Type u} [Mul α] [AddCommMonoid α] {n:Nat} (a b:Fin n→α),reflectedDotCF a b=dotCF a b`,`intro α mul inst n a b
exact reflectedDotPA ${R} n a b`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'matrix-reflection-finite',sharedReceipt:'list-sort-insert-core',host,cases,description:'Full native reflected Fin-vector sum, product and scalar matrix dot-product evaluation. PA immutable finite traversal/index bounds and full OfFn list correspondence, generic original monoid/operation assumptions preserved and processed as finite observed operations; no arbitrary function equality.'})
