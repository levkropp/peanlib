import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.Fin.Rotate\nimport Replay\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('abbrev VecShift')[0]+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeFinEquivArithmetic.lean.inc')+'\n'+read('survey/ScopeFinRotateEquiv.lean.inc')+'\n'+read('survey/ScopeFinRotateModGraph.lean.inc')+'\nuniverse u v\n'
const c=(source,type,intro,proof)=>['fin_rotate_mod_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : FMCert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative',E=`feRotateEquivCF (fmBase ${C})`,Z='feZeroCF n (Nat.pos_of_ne_zero (NeZero.ne n))'
const cases=[
c('finRotate_apply',`∀ {n:Nat} (i:Fin n),(${E} n).toFun i=Fin.add i (feOneCF i)`,'n i','exact feRotAddOnePA cert i'),
c('finRotate_succ_apply',`∀ {n:Nat} (i:Fin (n+1)),(${E} (n+1)).toFun i=Fin.add i (feOneCF i)`,'n i','exact feRotAddOnePA cert i'),
c('finRotate_apply_zero',`∀ {n:Nat},(${E} (n+1)).toFun (feZeroCF (n+1) (Nat.zero_lt_succ n))=feOneCF (feZeroCF (n+1) (Nat.zero_lt_succ n))`,'n','exact feRotApplyZeroPA cert n'),
c('finRotate_symm_apply',`∀ {n:Nat} (i:Fin n),(${E} n).invFun i=Fin.sub i (feOneCF i)`,'n i','exact feRotSubOnePA cert i'),
c('finRotate_succ_symm_apply',`∀ {n:Nat} [NeZero n] (i:Fin n),(${E} n).invFun i=Fin.sub i (feOneCF i)`,'n inst i','exact feRotSubOnePA cert i'),
c('coe_finRotate_symm_of_ne_zero',`∀ {n:Nat} [NeZero n] {i:Fin n},i≠${Z}→((${E} n).invFun i).val=i.val-1`,'n inst i h','exact feRotSymmNonzeroPA cert i (Nat.pos_of_ne_zero (NeZero.ne n)) h'),
c('finRotate_symm_lt_iff_ne_zero',`∀ {n:Nat} [NeZero n] (i:Fin n),((${E} n).invFun i).val<i.val ↔ i≠${Z}`,'n inst i','exact feRotSymmLtPA cert i (Nat.pos_of_ne_zero (NeZero.ne n))'),
c('lt_finRotate_iff_ne_neg_one',`∀ {n:Nat} [NeZero n] (i:Fin n),i.val<((${E} n).toFun i).val ↔ i≠ -feOneCF i`,'n inst i','exact feRotNegLastIffPA cert i')
]
await groupedCohort({stage:process.argv[2],taskId:'finrotmod_09a42533a717c4b0',cohort:'fin-rotate-mod',host,cases,description:'New compound PA receipt extends exact finite split arithmetic with Euclidean remainder small/self/once-offset/zero uniqueness. Native full finite rotation and inverse normalized to clean certified permutation, forward/backward modular arithmetic incl zero/one modulus boundaries and strict order.'})
