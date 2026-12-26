import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.LinearAlgebra.Matrix.Notation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeMatrixDotFinite.lean.inc')+'\nuniverse u v w z\nopen Peanlib.MatrixDotFinite Peanlib.FinTupleCons\n'

const c=(source,type,proof)=>['matrix_dot_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {α:Type u} [AddCommMonoid α] [Mul α]'
const cases=[
c("Matrix.cons_val'",`∀ {α:Type u} {n:Nat} {ι:Type v} (v:ι→α) (B:Fin n→ι→α) (i:Fin (n+1)) (j:ι),vCons v B i j=vCons (v j) (fun i=>B i j) i`,`intro α n ι v B i j
exact rowConsReadPA ${R} v B i j`),
c('Matrix.cons_dotProduct',`∀ {α:Type u} {n:Nat} [AddCommMonoid α] [Mul α] (x:α) (v:Fin n→α) (w:Fin (n+1)→α),dotCF (vCons x v) w=x*vHead w+dotCF v (vTail w)`,`intro α n inst mul x v w
exact consDotLeftPA ${R} x v w`),
c('Matrix.dotProduct_cons',`∀ {α:Type u} {n:Nat} [AddCommMonoid α] [Mul α] (v:Fin (n+1)→α) (x:α) (w:Fin n→α),dotCF v (vCons x w)=vHead v*x+dotCF (vTail v) w`,`intro α n inst mul v x w
exact consDotRightPA ${R} v x w`),
c('Matrix.cons_dotProduct_cons',`∀ {α:Type u} {n:Nat} [AddCommMonoid α] [Mul α] (x:α) (v:Fin n→α) (y:α) (w:Fin n→α),dotCF (vCons x v) (vCons y w)=x*y+dotCF v w`,`intro α n inst mul x v y w
exact consDotBothPA ${R} x v y w`),
c('Matrix.vec2_dotProduct',T+` (v w:Fin 2→α),dotCF v w=v (zeroAt 1)*w (zeroAt 1)+v (zeroAt 0).succ*w (zeroAt 0).succ`,`intro α inst mul v w
exact dotTwoPA ${R} v w`),
c('Matrix.vec3_dotProduct',T+` (v w:Fin 3→α),dotCF v w=v (zeroAt 2)*w (zeroAt 2)+v (zeroAt 1).succ*w (zeroAt 1).succ+v (zeroAt 0).succ.succ*w (zeroAt 0).succ.succ`,`intro α inst mul v w
exact dotThreePA ${R} v w`),
c("Matrix.vec2_dotProduct'",T+` {a b d e:α},dotCF (vTwo a b) (vTwo d e)=a*d+b*e`,`intro α inst mul a b d e
exact dotTwoLiteralPA ${R} a b d e`),
c("Matrix.vec3_dotProduct'",T+` {a b d e f g:α},dotCF (vThree a b d) (vThree e f g)=a*e+b*f+d*g`,`intro α inst mul a b d e f g
exact dotThreeLiteralPA ${R} a b d e f g`),
c('injective_pair_iff_ne',`∀ {α:Type u} {x y:α},Function.Injective (vTwo x y)↔x≠y`,`intro α x y
exact pairInjPA ${R} x y`)
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'matrix-dot-finite',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native finite Fin-index matrix row reads and scalar dotProduct with every original arbitrary AddCommMonoid/Mul carrier assumption retained. PA finite enumeration/index/shift table certified correspondence to List.ofFn and native foldr; generic supplied operations used only on finitely read values. Full stock original source exact normalization, no function extensionality.'})
