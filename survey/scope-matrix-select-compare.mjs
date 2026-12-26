import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.Matrix.Basis\nimport Mathlib.LinearAlgebra.Matrix.RowCol\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeMatrixSelect.lean.inc')+'\nuniverse u v w\nopen Peanlib.MatrixSelect\n'
const c=(source,type,proof)=>['matrix_select_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const T='∀ {M:Type u} {N:Type v} {A:Type w} [DecidableEq M] [DecidableEq N] [Zero A]'
const D='∀ {N:Type v} {A:Type u} [DecidableEq N] [Zero A]'
const U='∀ {M:Type v} {N:Type w} {A:Type u}'
const cases=[
c('Matrix.single_apply_same',T+' (i:M) (j:N) (a:A),singleCF i j a i j=a',`intro M N A instM instN instA i j a
exact andYesPA ${R} (i=i) (j=j) a 0 rfl rfl`),
c('Matrix.single_apply_of_ne',T+' (i:M) (j:N) (a:A) (i\':M) (j\':N),¬(i=i\'∧j=j\')→singleCF i j a i\' j\'=0',`intro M N A instM instN instA i j a i' j' hn
exact andNoPA ${R} (i=i') (j=j') a 0 hn`),
c('Matrix.single_apply_of_row_ne',T+' {i i\':M},i≠i\'→∀ (j j\':N) (a:A),singleCF i j a i\' j\'=0',`intro M N A instM instN instA i i' hn j j' a
exact andNoPA ${R} (i=i') (j=j') a 0 (fun h=>hn h.1)`),
c('Matrix.single_apply_of_col_ne',T+' (i i\':M) {j j\':N},j≠j\'→∀ (a:A),singleCF i j a i\' j\'=0',`intro M N A instM instN instA i i' j j' hn a
exact andNoPA ${R} (i=i') (j=j') a 0 (fun h=>hn h.2)`),
c('Matrix.diagonal_apply_eq',D+' (d:N→A) (i:N),diagonalCF d i i=d i',`intro N A instN instA d i
exact iteValueYesPA ${R} (i=i) (d i) 0 rfl`),
c('Matrix.diagonal_apply_ne',D+' (d:N→A) {i j:N},i≠j→diagonalCF d i j=0',`intro N A instN instA d i j h
exact iteValueNoPA ${R} (i=j) (d i) 0 h`),
c("Matrix.diagonal_apply_ne'",D+' (d:N→A) {i j:N},j≠i→diagonalCF d i j=0',`intro N A instN instA d i j h
exact iteValueNoPA ${R} (i=j) (d i) 0 (fun e=>h e.symm)`),

]
await groupedCohort({stage:process.argv[2],taskId:'matrix_select_5e49b66512d4a7f6',cohort:'matrix-select',host,cases,description:'Actual original matrix single/diagonal/update finite switch computations. Independent PA selector uniqueness, paired row/column-address graph and nested choice join; finite local equality bits and 2 opaque selected payload labels decode to arbitrary supplied domains/codomain, no function extensionality or global unbounded enumeration assumptions.'})
