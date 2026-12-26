import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Matrix.Block\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeMatrixSelect.lean.inc')+'\n'+read('survey/ScopeMatrixBlock.lean.inc')+'\nuniverse u v w z\nopen Peanlib.MatrixSelect\n'
const c=(source,type,proof)=>['matrix_select_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const H='∀ {M:Type u} {N:Type v} {O:Type w} {R:Type z} [DecidableEq O] [Zero R]'
const D='∀ {O:Type u} {M:O→Type v} {N:O→Type w} {R:Type z} [DecidableEq O] [Zero R]'
const cases=[
c('Matrix.blockDiagonal_apply_eq',H+' (A:O→Matrix M N R) (i:M) (j:N) (k:O),blockCF A (i,k) (j,k)=A k i j',`intro M N O R de zz A i j k
exact blockEqPA ${R} A i j k`),
c('Matrix.blockDiagonal_apply_ne',H+" (A:O→Matrix M N R) (i:M) (j:N) {k k':O},k≠k'→ blockCF A (i,k) (j,k')=0",`intro M N O R de zz A i j k k' h
exact blockNePA ${R} A i j h`),
c("Matrix.blockDiagonal'_apply_eq",D+' (A:∀ i,Matrix (M i) (N i) R) (k:O) (i:M k) (j:N k),blockDepCF A ⟨k,i⟩ ⟨k,j⟩=A k i j',`intro O M N R de zz A k i j
exact blockDepEqPA ${R} A k i j`),
c("Matrix.blockDiagonal'_apply_ne",D+" (A:∀ i,Matrix (M i) (N i) R) {k k':O} (i:M k) (j:N k'),k≠k'→ blockDepCF A ⟨k,i⟩ ⟨k',j⟩=0",`intro O M N R de zz A k k' i j h
exact blockDepNePA ${R} A i j h`),
c("Matrix.blockDiagonal'_eq_blockDiagonal",H+" (A:O→Matrix M N R) {k k':O} (i:M) (j:N),blockCF A (i,k) (j,k')=blockDepCF (M:=fun _=>M) (N:=fun _=>N) A ⟨k,i⟩ ⟨k',j⟩",`intro M N O R de zz A k k' i j
exact blockCrossPA ${R} A i j`)
]
await groupedCohort({stage:process.argv[2],taskId:'matrix_select_5e49b66512d4a7f6',cohort:'matrix-block',sharedReceipt:'matrix-select',host,cases,description:'Actual homogeneous/dependent matrix block diagonal local scalar selectors, with supplied dependent index families and all original DecidableEq/Zero assumptions preserved. PA equality bit branch realization through checked selector uniqueness and stock dependent transport, no extensionality.'})
