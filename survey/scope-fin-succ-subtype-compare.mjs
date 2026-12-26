import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.Fin.Rotate\nimport Replay\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('abbrev VecShift')[0]+'\nend Peanlib.ScopeListSum\n'+read('survey/ScopeFinEquivArithmetic.lean.inc')+'\n'+read('survey/ScopeFinRotateEquiv.lean.inc')+'\n'+read('survey/ScopeFinSuccEquivGraph.lean.inc')+'\n'+read('survey/ScopeFinSuccSubtypeGraph.lean.inc')+'\nuniverse u v\n'
const c=(source,type,intro,proof)=>['fin_succ_subtype_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : FECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative',R=`feRemoveCF ${C}`,S=`feSuccSubtypeCF ${C}`
const cases=[
c("finSuccEquiv'_ne_last_apply",`∀ {n:Nat} {i j:Fin (n+1)} (hi:i≠Fin.last n) (_hj:j≠i),${R} i j=some (fePredAboveCF ${C} (i.castLT (finRotNonlastBoundPA ${C} i hi)) j)`,'n i j hi hj','exact feRemoveNeLastPA cert i j hi hj'),
c('finSuccAboveEquiv_apply',`∀ {n:Nat} (p:Fin (n+1)) (i:Fin n),(${S} p).toFun i=⟨p.succAbove i,feSuccNePA ${C} p i⟩`,'n p i',`exact feForwardViaInv (${S} p) i _ (feSubtypeGetPA cert p _ (feRemoveSuccPA cert p i))`),
c('finSuccAboveEquiv_symm_apply_last',`∀ {n:Nat} (x:{x:Fin (n+1) // x≠Fin.last n}),(${S} (Fin.last n)).invFun x=x.1.castLT (finRotNonlastBoundPA ${C} x.1 x.2)`,'n x','exact feSubtypeGetPA cert (Fin.last n) x (feRemoveLastNonlastPA cert x.1 x.2)'),
c('finSuccAboveEquiv_symm_apply_ne_last',`∀ {n:Nat} {p:Fin (n+1)} (h:p≠Fin.last n) (x:{x:Fin (n+1) // x≠p}),(${S} p).invFun x=fePredAboveCF ${C} (p.castLT (finRotNonlastBoundPA ${C} p h)) x.1`,'n p h x','exact feSubtypeGetPA cert p x (feRemoveNeLastPA cert p x.1 h x.2)')
]
await groupedCohort({stage:process.argv[2],taskId:'finequiv_c0892d67811d429e',cohort:'fin-succ-subtype',sharedReceipt:'fin-equiv-arithmetic',host,cases,description:'Actual native Fin predecessor-above and punctured-subtype successor equivalence, PA predecessor/endpoint and removed-index Option graph ensures exact native projection and all inverse directions.'})
