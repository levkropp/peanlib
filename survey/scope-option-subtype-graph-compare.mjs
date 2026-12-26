
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeOptionResidualGraph','ScopeOptionEquivGraph','ScopeOptionSubtypeGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Option.Basic\nimport Mathlib.Logic.Equiv.Option\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeOptionResidual Peanlib.ScopeOptionEquiv Peanlib.ScopeOptionSubtype\n'
const c=(source,type,intro,proof)=>['option_subtype_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c('Equiv.optionSubtype_apply_symm_apply','∀ {α:Type u} {β:Type v} [DecidableEq β] (x:β) (e:{e:Option α≃β // e.toFun none=x}) (b:{b:β // b≠x}),some (subtypeInvCF Replay.exportedNegative x e b)=e.1.invFun b.1','α β inst x e b','exact someGetPA certificate _ _'),
c('Equiv.optionSubtype_symm_apply_symm_apply','∀ {α:Type u} {β:Type v} [DecidableEq β] (x:β) (e:α≃{b:β // b≠x}) (b:{b:β // b≠x}),subtypeSelectCF x e b.1=some (e.invFun b)','α β inst x e b','exact selectPresentPA certificate x e b.1 b.2'),
c('Equiv.optionSubtypeNe_symm_self','∀ {α:Type u} [DecidableEq α] (a:α),subtypeSelectCF a (Equiv.refl {b:α // b≠a}) a=none','α inst a','exact selectAbsentPA certificate a _'),
c('Equiv.optionSubtypeNe_symm_of_ne','∀ {α:Type u} [DecidableEq α] {a b:α} (hba:b≠a),subtypeSelectCF a (Equiv.refl {y:α // y≠a}) b=some ⟨b,hba⟩','α inst a b hba','exact selectPresentPA certificate a _ b hba')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'option-subtype-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual option subtype equivalence pointwise inverse projections: native distinguished element selection and finite presence tag decode; avoid outer function extensionality by direct axiom-free scalar projection of actual operation.'})
