import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs';import {createHash} from 'node:crypto'
const host='import Mathlib.LinearAlgebra.Matrix.Determinant.Basic\nimport Replay\nset_option linter.unusedVariables false\n'+
read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeListOfFnFind.lean.inc').split('namespace Peanlib.ScopeListSum')[0]+'\n'+read('survey/ScopeMatrixDetSmall.lean.inc')+'\nuniverse u\nopen Peanlib.MatrixDetSmall\nopen scoped Peanlib.MatrixDetSmall\n'
const R='Replay.exportedNegative';
const c=(source,type,proof)=>['matrix_det_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const T='∀ {R:Type u} [CommRing R]'
const cases=[
c('Matrix.det_fin_zero',T+` {A:Matrix (Fin 0) (Fin 0) R},detZeroCF A=1`,`intro R inst A
exact detZeroPA ${R} A`),
c('Matrix.det_fin_one',T+` (A:Matrix (Fin 1) (Fin 1) R),detOneCF A=A (f0 0) (f0 0)`,`intro R inst A
exact detOnePA ${R} A`),
c('Matrix.det_fin_one_of',T+` (a:R),detOneCF (matOneCF a)=a`,`intro R inst a
exact detOneLiteralPA ${R} a`),
c('Matrix.det_fin_two',T+` (A:Matrix (Fin 2) (Fin 2) R),detTwoCF A=A (f0 1) (f0 1)*A (f1 0) (f1 0)-A (f0 1) (f1 0)*A (f1 0) (f0 1)`,`intro R inst A
exact detTwoPA ${R} A`),
c('Matrix.det_fin_two_of',T+` (a b d e:R),detTwoCF (matTwoCF a b d e)=a*e-b*d`,`intro R inst a b d e
exact detTwoLiteralPA ${R} a b d e`),
c('Matrix.det_fin_three',T+` (A:Matrix (Fin 3) (Fin 3) R),detThreeCF A=A (f0 2) (f0 2)*A (f1 1) (f1 1)*A (f2 0) (f2 0)
      -A (f0 2) (f0 2)*A (f1 1) (f2 0)*A (f2 0) (f1 1)
      -A (f0 2) (f1 1)*A (f1 1) (f0 2)*A (f2 0) (f2 0)
      +A (f0 2) (f1 1)*A (f1 1) (f2 0)*A (f2 0) (f0 2)
      +A (f0 2) (f2 0)*A (f1 1) (f0 2)*A (f2 0) (f1 1)
      -A (f0 2) (f2 0)*A (f1 1) (f1 1)*A (f2 0) (f0 2)`,`intro R inst A
exact detThreePA ${R} A`)
]
await groupedCohort({stage:process.argv[2],taskId:'matrix_det_small_9f1b1ae6520de564',cohort:'matrix-det-small',host,cases,description:'Actual native Fin0/1/2/3 determinant scalar computations with whole supplied CommRing assumption preserved. New independently checked PA finite signed permutation enumeration (all two and six bounded distinct rows), inversion-bit and parity remainder classification and trivial empty sign; clean native determinant scalar expansions kernel-defeq; generic ring laws only for final polynomial arrangement.'})
