import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Matrix.Block\nimport Mathlib.Data.Matrix.ColumnRowPartitioned\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeMatrixSelect.lean.inc')+'\n'+read('survey/ScopeMatrixTaggedBlocks.lean.inc')+'\nuniverse u v w x y\nopen Peanlib.MatrixSelect\n'
const c=(source,type,proof)=>['matrix_select_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const B='∀ {P:Type u} {Q:Type v} {M:Type w} {N:Type x} {R:Type y} (A:Matrix M P R) (B:Matrix M Q R) (C:Matrix N P R) (D:Matrix N Q R)'
const W='∀ {R:Type u} {M:Type v} {N:Type w} {K:Type x} (A:Matrix M K R) (B:Matrix N K R)'
const C='∀ {R:Type u} {K:Type v} {M:Type w} {N:Type x} (A:Matrix K M R) (B:Matrix K N R)'
const cases=[
c('Matrix.fromBlocks_apply₁₁',B+' (i:M) (j:P),fromBlocksCF A B C D (.inl i) (.inl j)=A i j',`intro P Q M N R A B C D i j
exact blockReadPA ${R} A B C D (.inl i) (.inl j)`),
c('Matrix.fromBlocks_apply₁₂',B+' (i:M) (j:Q),fromBlocksCF A B C D (.inl i) (.inr j)=B i j',`intro P Q M N R A B C D i j
exact blockReadPA ${R} A B C D (.inl i) (.inr j)`),
c('Matrix.fromBlocks_apply₂₁',B+' (i:N) (j:P),fromBlocksCF A B C D (.inr i) (.inl j)=C i j',`intro P Q M N R A B C D i j
exact blockReadPA ${R} A B C D (.inr i) (.inl j)`),
c('Matrix.fromBlocks_apply₂₂',B+' (i:N) (j:Q),fromBlocksCF A B C D (.inr i) (.inr j)=D i j',`intro P Q M N R A B C D i j
exact blockReadPA ${R} A B C D (.inr i) (.inr j)`),
c('Matrix.fromRows_apply_inl',W+' (i:M) (j:K),rowsCF A B (.inl i) j=A i j',`intro R M N K A B i j
exact rowLeftPA ${R} A B i j`),
c('Matrix.fromRows_apply_inr',W+' (i:N) (j:K),rowsCF A B (.inr i) j=B i j',`intro R M N K A B i j
exact rowRightPA ${R} A B i j`),
c('Matrix.fromCols_apply_inl',C+' (i:K) (j:M),colsCF A B i (.inl j)=A i j',`intro R K M N A B i j
exact colLeftPA ${R} A B i j`),
c('Matrix.fromCols_apply_inr',C+' (i:K) (j:N),colsCF A B i (.inr j)=B i j',`intro R K M N A B i j
exact colRightPA ${R} A B i j`)
]
await groupedCohort({stage:process.argv[2],taskId:'matrix_select_5e49b66512d4a7f6',cohort:'matrix-tagged-block',sharedReceipt:'matrix-select',host,cases,description:'Actual original finite tagged matrix partition reads. PA selector uniqueness canonicalizes each Sum tag and checked paired-address projections determine which of four differently typed native payload branches can be decoded (address 0/1/2/5); arbitrary original index/carrier types preserved. No extensional equality or assumption of finite indexing of opaque payload domains.'})
