
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeOptionResidualGraph','ScopeOptionEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Option.Basic\nimport Mathlib.Logic.Equiv.Option\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeOptionResidual Peanlib.ScopeOptionEquiv\n'
const c=(source,type,intro,proof)=>['option_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const R='removeAuxCF Replay.exportedNegative',E='removeEquivCF Replay.exportedNegative',C='optionCongrCF Replay.exportedNegative'
const pr='∀ {α:Type u} {β:Type v} (e:Option α≃Option β)'
const cases=[]
for(const n of ['Equiv.removeNoneAux_some','Equiv.removeNone_aux_some','Equiv.removeNone_some']){
 const f=n==='Equiv.removeNone_some'?E:R
 cases.push(c(n,`${pr} {x:α},(∃ y,e.toFun (some x)=some y) → some (${f === E?`(${f} e).toFun`:f+" e"} x)=e.toFun (some x)`,'α β e x h','exact removeSomePA certificate e x h'))
}
for(const n of ['Equiv.removeNoneAux_none','Equiv.removeNone_aux_none','Equiv.removeNone_none']){
 const f=n==='Equiv.removeNone_none'?E:R
 cases.push(c(n,`${pr} {x:α},e.toFun (some x)=none → some (${f === E?`(${f} e).toFun`:f+" e"} x)=e.toFun none`,'α β e x h','exact removeNonePA certificate e x h'))
}
for(const n of ['Equiv.removeNoneAux_inv','Equiv.removeNone_aux_inv'])cases.push(c(n,`${pr} (x:α),${R} e.symm (${R} e x)=x`,'α β e x','exact removeInvPA certificate e x'))
cases.push(c('Equiv.some_removeNone_iff',`${pr} {x:α},some ((${E} e).toFun x)=e.toFun none ↔ e.invFun none=some x`,'α β e x','exact removeIffPA certificate e x'))
cases.push(c('Equiv.removeNone_optionCongr',`∀ {α:Type u} {β:Type v} (e:α≃β),${E} (${C} e)=e`,'α β e','exact optionCongrRemovePA certificate e'))
cases.push(c('Equiv.optionCongr_injective',`∀ {α:Type u} {β:Type v},Function.Injective (fun e:α≃β=>${C} e)`,'α β e f h','exact optionCongrInjPA certificate h'))
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'option-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native Option equivalence removing none, clean dependent selector and fallback disjoint PA presence tags, inverse on all branches, whole equivalence recovery and injection without funext.'})
