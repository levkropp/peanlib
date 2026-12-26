import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.Fin.Rotate\nimport Replay\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('abbrev VecShift')[0]+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeFinEquivArithmetic.lean.inc')+'\n'+read('survey/ScopeFinRotateEquiv.lean.inc')+'\nuniverse u v\n'
const c=(source,type,intro,proof)=>['fin_rotate_equiv_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : FECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative',R=`finRotForwardCF ${C}`
const cases=[
c('finRotate_of_lt',`∀ {n k:Nat} (h:k<n),${R} (⟨k,feLeft ${C} (n:=1) h⟩:Fin (n+1))=⟨k+1,feSucc ${C} h⟩`,'n k h','exact finRotLtPA cert h'),
c("finRotate_last'",`∀ {n:Nat},${R} (⟨n,Nat.lt_succ_self n⟩:Fin (n+1))=⟨0,Nat.zero_lt_succ n⟩`,'n','exact finRotLastPA cert n'),
c('finRotate_last',`∀ {n:Nat},${R} (Fin.last n)=⟨0,Nat.zero_lt_succ n⟩`,'n','exact finRotLastPA cert n'),
c('coe_finRotate_of_ne_last',`∀ {n:Nat} {i:Fin (n+1)},i≠Fin.last n→(${R} i).val=i.val+1`,'n i h','exact finRotValNonlastPA cert i h'),
c('coe_finRotate',`∀ {n:Nat} (i:Fin (n+1)),(${R} i).val=if i=Fin.last n then 0 else i.val+1`,'n i','exact finRotValPA cert i'),
c('lt_finRotate_iff_ne_last',`∀ {n:Nat} (i:Fin (n+1)),i.val<(${R} i).val ↔ i≠Fin.last n`,'n i','exact finRotLtIffPA cert i')
]
await groupedCohort({stage:process.argv[2],taskId:'finequiv_c0892d67811d429e',cohort:'fin-rotate-equiv',sharedReceipt:'fin-equiv-arithmetic',host,cases,description:'Actual native Fin successor rotation as ordered block flip and cast. PA arithmetic bound, endpoint uniqueness, successor increment/no-wrap and strict order; actual source pointwise kernel-defeq to certified finite split representation.'})
