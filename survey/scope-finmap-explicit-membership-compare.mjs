import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.LinearAlgebra.Matrix.Notation\nimport Mathlib.Data.Finmap\nimport Replay\nset_option linter.unusedVariables false\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeMatrixDotFinite.lean.inc')+'\nuniverse u v w z\nopen Peanlib.MatrixDotFinite Peanlib.FinTupleCons\n'

const c=(source,type,proof)=>['finmap_mem_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Finmap.notMem_empty','∀ {K:Type u} {V:K→Type v} {a:K},a∉([]:List K)',`intro K V a h
obtain ⟨i,e⟩:=basicMemGetPA (shiftC ${R}) (zeroC ${R}) h
exact Nat.not_lt_zero _ i.isLt`),
c('Finmap.mem_singleton','∀ {K:Type u} {V:K→Type v} (x y:K) (b:V y),x∈[y]↔x=y',`intro K V x y b
exact basicSingletonMemPA (shiftC ${R}) (unshiftC ${R}) (zeroC ${R}) x y`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'finmap-explicit-membership',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual empty and singleton Finmap key membership on explicit constructors. Native Finmap multiset key normalization reduces to finite list membership; PA finite index bounds formal witness/no witness and singleton index correspondence. Original arbitrary key/value carriers preserved, no DecidableEq extra assumption.'})
