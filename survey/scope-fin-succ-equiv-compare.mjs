import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.Fin.Rotate\nimport Replay\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('abbrev VecShift')[0]+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeFinEquivArithmetic.lean.inc')+'\n'+read('survey/ScopeFinRotateEquiv.lean.inc')+'\n'+read('survey/ScopeFinSuccEquivGraph.lean.inc')+'\nuniverse u v\n'
const c=(source,type,intro,proof)=>['fin_succ_equiv_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : FECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative',R=`feRemoveCF ${C}`,E=`feRemoveEquivCF ${C}`,Z='(⟨0,Nat.zero_lt_succ n⟩:Fin (n+1))',L='(Fin.last n)'
const cases=[
c("finSuccEquiv'_at",`∀ {n:Nat} (i:Fin (n+1)),${R} i i=none`,'n i','exact feRemoveAtPA cert i'),
c("finSuccEquiv'_succAbove",`∀ {n:Nat} (i:Fin (n+1)) (j:Fin n),${R} i (i.succAbove j)=some j`,'n i j','exact feRemoveSuccPA cert i j'),
c("finSuccEquiv'_below",`∀ {n:Nat} {i:Fin (n+1)} {m:Fin n},m.castSucc<i → ${R} i m.castSucc=some m`,'n i m h','exact feRemoveBelowCastPA cert i m h'),
c("finSuccEquiv'_above",`∀ {n:Nat} {i:Fin (n+1)} {m:Fin n},i≤m.castSucc → ${R} i m.succ=some m`,'n i m h','exact feRemoveAboveSuccPA cert i m h'),
c("finSuccEquiv'_symm_none",`∀ {n:Nat} (i:Fin (n+1)),(${E} i).invFun none=i`,'n i','exact (congrArg (feRestoreCF i) (feRemoveAtPA cert i)).symm.trans (feRemoveLeftPA cert i i)'),
c("finSuccEquiv'_symm_some",`∀ {n:Nat} (i:Fin (n+1)) (j:Fin n),(${E} i).invFun (some j)=i.succAbove j`,'n i j','exact (congrArg (feRestoreCF i) (feRemoveSuccPA cert i j)).symm.trans (feRemoveLeftPA cert i (i.succAbove j))'),
c("finSuccEquiv'_eq_some",`∀ {n:Nat} {i j:Fin (n+1)} {k:Fin n},${R} i j=some k ↔ j=i.succAbove k`,'n i j k','exact feRemoveEqSomePA cert i j k'),
c("finSuccEquiv'_eq_none",`∀ {n:Nat} {i j:Fin (n+1)},${R} i j=none ↔ i=j`,'n i j','exact feRemoveEqNonePA cert i j'),
...["finSuccEquiv'_symm_some_below","finSuccEquiv'_symm_coe_below"].map(n=>c(n,`∀ {n:Nat} {i:Fin (n+1)} {m:Fin n},m.castSucc<i → (${E} i).invFun (some m)=m.castSucc`,'n i m h',`exact (congrArg (feRestoreCF i) (feRemoveBelowCastPA cert i m h)).symm.trans (feRemoveLeftPA cert i m.castSucc)`)),
...["finSuccEquiv'_symm_some_above","finSuccEquiv'_symm_coe_above"].map(n=>c(n,`∀ {n:Nat} {i:Fin (n+1)} {m:Fin n},i≤m.castSucc → (${E} i).invFun (some m)=m.succ`,'n i m h',`exact (congrArg (feRestoreCF i) (feRemoveAboveSuccPA cert i m h)).symm.trans (feRemoveLeftPA cert i m.succ)`)),
c('finSuccEquiv_zero',`∀ {n:Nat},${R} ${Z} ${Z}=none`,'n',`exact feRemoveAtPA cert ${Z}`),
c('finSuccEquiv_succ',`∀ {n:Nat} (m:Fin n),${R} ${Z} m.succ=some m`,'n m',`exact feRemoveAboveSuccPA cert ${Z} m (Nat.zero_le _)`),
c('finSuccEquiv_last',`∀ (n:Nat),${R} (⟨0,Nat.zero_lt_succ (n+1)⟩:Fin (n+1+1)) (Fin.last (n+1))=some (Fin.last n)`,'n','exact feRemoveAboveSuccPA cert _ (Fin.last n) (Nat.zero_le _)'),
c('finSuccEquiv_symm_none',`∀ {n:Nat},(${E} ${Z}).invFun none=${Z}`,'n',`exact (congrArg (feRestoreCF ${Z}) (feRemoveAtPA cert ${Z})).symm.trans (feRemoveLeftPA cert ${Z} ${Z})`),
c('finSuccEquiv_symm_some',`∀ {n:Nat} (m:Fin n),(${E} ${Z}).invFun (some m)=m.succ`,'n m',`exact (congrArg (feRestoreCF ${Z}) (feRemoveAboveSuccPA cert ${Z} m (Nat.zero_le _))).symm.trans (feRemoveLeftPA cert ${Z} m.succ)`),
c('finSuccEquiv_eq_some',`∀ {n:Nat} {i:Fin (n+1)} {j:Fin n},${R} ${Z} i=some j ↔ i=j.succ`,'n i j',`exact (feRemoveEqSomePA cert ${Z} i j).trans (Iff.of_eq (congrArg (fun z=>i=z) (feSuccZeroPA cert j)))`),
c('finSuccEquiv_eq_none',`∀ {n:Nat} {i:Fin (n+1)},${R} ${Z} i=none ↔ i=${Z}`,'n i',`exact (feRemoveEqNonePA cert ${Z} i).trans eq_comm`),
c("finSuccEquiv'_last_apply_castSucc",`∀ {n:Nat} (i:Fin n),${R} ${L} i.castSucc=some i`,'n i',`exact feRemoveBelowCastPA cert ${L} i i.isLt`),
c("finSuccEquiv'_last_apply",`∀ {n:Nat} {i:Fin (n+1)} (h:i≠Fin.last n),${R} ${L} i=some (i.castLT (finRotNonlastBoundPA ${C} i h))`,'n i h','exact feRemoveLastNonlastPA cert i h'),
c('finSuccEquivLast_castSucc',`∀ {n:Nat} (i:Fin n),${R} ${L} i.castSucc=some i`,'n i',`exact feRemoveBelowCastPA cert ${L} i i.isLt`),
c('finSuccEquivLast_last',`∀ {n:Nat},${R} ${L} ${L}=none`,'n',`exact feRemoveAtPA cert ${L}`),
c('finSuccEquivLast_symm_some',`∀ {n:Nat} (i:Fin n),(${E} ${L}).invFun (some i)=i.castSucc`,'n i',`exact (congrArg (feRestoreCF ${L}) (feRemoveBelowCastPA cert ${L} i i.isLt)).symm.trans (feRemoveLeftPA cert ${L} i.castSucc)`),
c('finSuccEquivLast_symm_none',`∀ {n:Nat},(${E} ${L}).invFun none=${L}`,'n',`exact (congrArg (feRestoreCF ${L}) (feRemoveAtPA cert ${L})).symm.trans (feRemoveLeftPA cert ${L} ${L})`)
]
await groupedCohort({stage:process.argv[2],taskId:'finequiv_c0892d67811d429e',cohort:'fin-succ-equiv',sharedReceipt:'fin-equiv-arithmetic',host,cases,description:'Actual native arbitrary deleted-integer-index Fin successor equivalence with Option: PA bounded index removal/insertion and predecessor-to-successor reconstruction, clean dependent Fin.insertNth equation transports and inverse on all branches, original pointwise exact types.'})
