
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeProdEquivGraph','ScopeOptionResidualGraph','ScopeSumEquivGraph','ScopeOptionProdEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Logic.Equiv.Prod\nimport Mathlib.Logic.Equiv.Sum\nimport Mathlib.Logic.Equiv.Option\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeProdEquiv Peanlib.ScopeSumEquiv Peanlib.ScopeOptionProdEquiv\n'
const c=(source,type,intro,proof)=>['option_prod_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const E='optProdCF Replay.exportedNegative α β'
const U='optSumCF.{u,v} Replay.exportedNegative α'
const cases=[
c('optionProdEquiv_mk_none',`∀ {α:Type u} {β:Type v} (b:β),(${E}).toFun (none,b)=Sum.inl b`,'α β b',`exact forwardViaInversePA (${E}) (none,b) (Sum.inl b) rfl`),
c('optionProdEquiv_mk_some',`∀ {α:Type u} {β:Type v} (a:α) (b:β),(${E}).toFun (some a,b)=Sum.inr (a,b)`,'α β a b',`exact forwardViaInversePA (${E}) (some a,b) (Sum.inr (a,b)) rfl`),
c('optionProdEquiv_symm_inl',`∀ {α:Type u} {β:Type v} (b:β),(${E}).invFun (Sum.inl b)=(none,b)`,'α β b',`exact inverseViaForwardPA (${E}) (none,b) (Sum.inl b) rfl`),
c('optionProdEquiv_symm_inr',`∀ {α:Type u} {β:Type v} (p:α×β),(${E}).invFun (Sum.inr p)=p.map some id`,'α β p',`exact inverseViaForwardPA (${E}) (p.map some id) (Sum.inr p) rfl`),
c('Equiv.optionEquivSumPUnit_none',`∀ {α:Type u},(${U}).toFun none=Sum.inr PUnit.unit`,'α',`exact forwardViaInversePA (${U}) none (Sum.inr PUnit.unit) rfl`),
c('Equiv.optionEquivSumPUnit_some',`∀ {α:Type u} (a:α),(${U}).toFun (some a)=Sum.inl a`,'α a',`exact forwardViaInversePA (${U}) (some a) (Sum.inl a) rfl`),
c('Equiv.optionEquivSumPUnit_coe',`∀ {α:Type u} (a:α),(${U}).toFun (some a)=Sum.inl a`,'α a',`exact forwardViaInversePA (${U}) (some a) (Sum.inl a) rfl`),
c('Equiv.optionEquivSumPUnit_symm_inl',`∀ {α:Type u} (a:α),(${U}).invFun (Sum.inl a)=some a`,'α a',`exact inverseViaForwardPA (${U}) (some a) (Sum.inl a) rfl`),
c('Equiv.optionEquivSumPUnit_symm_inr',`∀ {α:Type u} (a:PUnit.{v+1}),(${U}).invFun (Sum.inr a)=none`,'α a',`exact inverseViaForwardPA (${U}) none (Sum.inr a) rfl`)
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'option-prod-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual Option-product and Option-sum-unit equivalence coordinates through both certified PA tag inverse laws, explicit actual native pointwise source projection.'})
