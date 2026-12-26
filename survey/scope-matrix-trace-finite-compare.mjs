import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.LinearAlgebra.Matrix.Trace\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeMatrixDotFinite.lean.inc')+'\n'+read('survey/ScopeMatrixTraceFinite.lean.inc')+'\nuniverse u v w z\nopen Peanlib.MatrixDotFinite Peanlib.FinTupleCons Peanlib.MatrixTraceFinite\n'

const c=(source,type,proof)=>['matrix_trace_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {R:Type u} [AddCommMonoid R]'
const cases=[
c('Matrix.trace_fin_zero',T+' (A:Matrix (Fin 0) (Fin 0) R),traceCF A=0',`intro R inst A
exact traceZeroPA ${R} A`),
c('Matrix.trace_fin_one',T+' (A:Matrix (Fin 1) (Fin 1) R),traceCF A=A (zeroAt 0) (zeroAt 0)',`intro R inst A
exact traceOnePA ${R} A`),
c('Matrix.trace_fin_two',T+' (A:Matrix (Fin 2) (Fin 2) R),traceCF A=A (zeroAt 1) (zeroAt 1)+A (zeroAt 0).succ (zeroAt 0).succ',`intro R inst A
exact traceTwoPA ${R} A`),
c('Matrix.trace_fin_three',T+' (A:Matrix (Fin 3) (Fin 3) R),traceCF A=A (zeroAt 2) (zeroAt 2)+A (zeroAt 1).succ (zeroAt 1).succ+A (zeroAt 0).succ.succ (zeroAt 0).succ.succ',`intro R inst A
exact traceThreePA ${R} A`),
c('Matrix.trace_fin_one_of',T+' (a:R),traceCF (matOneCF a)=a',`intro R inst a
exact traceOneLiteralPA ${R} a`),
c('Matrix.trace_fin_two_of',T+' (a b d e:R),traceCF (matTwoCF a b d e)=a+e',`intro R inst a b d e
exact traceTwoLiteralPA ${R} a b d e`),
c('Matrix.trace_fin_three_of',T+' (a b c d e f g h i:R),traceCF (matThreeCF a b c d e f g h i)=a+e+i',`intro R inst a b c d e f g h i
exact traceThreeLiteralPA ${R} a b c d e f g h i`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'matrix-trace-finite',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual finite Fin-index matrix diagonal trace via checked PA ofFn table correspondence and finite sum succession; whole supplied AddCommMonoid preserved, no arbitrary function equality.'})
