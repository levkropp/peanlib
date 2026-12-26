import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Matrix.Basis\nimport Mathlib.LinearAlgebra.Matrix.RowCol\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeMatrixSelect.lean.inc')+'\n'+read('survey/ScopeMatrixUpdate.lean.inc')+'\nuniverse u v w\nopen Peanlib.MatrixSelect\n'
const c=(source,type,proof)=>['matrix_select_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {M:Type u} {N:Type v} {A:Type w} [DecidableEq M] [DecidableEq N] [Zero A]'
const D='∀ {N:Type v} {A:Type u} [DecidableEq N] [Zero A]'
const U='∀ {M:Type v} {N:Type w} {A:Type u}'
const cases=[
c('Matrix.updateRow_self',U+' {m:Matrix M N A} {i:M} {b:N→A} [DecidableEq M],rowNative m i b i=b',`intro M N A m i b inst
exact (rowNativeCF m i b i).trans (iteValueYesPA ${R} (i=i) b (m i) rfl)`),
c('Matrix.updateCol_self',U+' {m:Matrix M N A} {i:M} {j:N} {b:M→A} [DecidableEq N],colNative m j b i j=b i',`intro M N A m i j b inst
exact (colNativeCF m j b i j).trans (iteValueYesPA ${R} (j=j) (b i) (m i j) rfl)`),
c('Matrix.updateRow_ne',U+' {m:Matrix M N A} {i:M} {b:N→A} [DecidableEq M] {i\':M},i\'≠i→ rowNative m i b i\'=m i\'',`intro M N A m i b inst i' h
exact (rowNativeCF m i b i').trans (iteValueNoPA ${R} (i'=i) b (m i') h)`),
c('Matrix.updateCol_ne',U+' {m:Matrix M N A} {i:M} {j:N} {b:M→A} [DecidableEq N] {j\':N},j\'≠j→ colNative m j b i j\'=m i j\'',`intro M N A m i j b inst j' h
exact (colNativeCF m j b i j').trans (iteValueNoPA ${R} (j'=j) (b i) (m i j') h)`),
c('Matrix.updateRow_apply',U+' {m:Matrix M N A} {i:M} {j:N} {b:N→A} [DecidableEq M] {i\':M},rowNative m i b i\' j=(if i\'=i then b j else m i\' j)',`intro M N A m i j b inst i'
exact (congrArg (fun f=>f j) (rowNativeCF m i b i')).trans (iteApplyPA ${R} (fun f=>f j) (i'=i) b (m i'))`)
]
await groupedCohort({stage:process.argv[2],taskId:'matrix_select_5e49b66512d4a7f6',cohort:'matrix-update',sharedReceipt:'matrix-select',host,cases,description:'Actual original matrix single/diagonal/update finite switch computations. Independent PA selector uniqueness, paired row/column-address graph and nested choice join; finite local equality bits and 2 opaque selected payload labels decode to arbitrary supplied domains/codomain, no function extensionality or global unbounded enumeration assumptions.'})
