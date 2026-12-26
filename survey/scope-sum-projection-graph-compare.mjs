
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeSumProjectionGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w\nopen Peanlib.ScopeSumProjection\n'
const c=(source,type,intro,proof)=>['sum_projection_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]

const a3='∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] '
const a2='∀ {α:Type u} {β:Type v} [LE α] [LE β] '
const rows=[
['apply_inl_inl','(a:α),assocCF (Sum.inl (Sum.inl a): (α⊕β)⊕γ)=Sum.inl a','a','exact assocApplyPA certificate (.left a)'],
['apply_inl_inr','(b:β),assocCF (Sum.inl (Sum.inr b): (α⊕β)⊕γ)=Sum.inr (Sum.inl b)','b','exact assocApplyPA certificate (.middle b)'],
['apply_inr','(d:γ),assocCF (Sum.inr d: (α⊕β)⊕γ)=Sum.inr (Sum.inr d)','d','exact assocApplyPA certificate (.right d)'],
['symm_apply_inl','(a:α),assocInvCF (Sum.inl a:α⊕(β⊕γ))=Sum.inl (Sum.inl a)','a','exact assocInvApplyPA certificate (.left a)'],
['symm_apply_inr_inl','(b:β),assocInvCF (Sum.inr (Sum.inl b):α⊕(β⊕γ))=Sum.inl (Sum.inr b)','b','exact assocInvApplyPA certificate (.middle b)'],
['symm_apply_inr_inr','(d:γ),assocInvCF (Sum.inr (Sum.inr d):α⊕(β⊕γ))=Sum.inr d','d','exact assocInvApplyPA certificate (.right d)']
]
const cases=[]
for(const head of ['OrderIso.sumAssoc_','OrderIso.sumLexAssoc_'])for(const [name,type,binder,proof] of rows)cases.push(c(head+name,a3+type,'α β γ inst1 inst2 inst3 '+binder,proof))
for(const name of ['inl','symm_inl'])cases.push(c('OrderIso.sumDualDistrib_'+name,a2+'(a:α),sumIdCF (Sum.inl a:α⊕β)=Sum.inl a','α β inst1 inst2 a','exact sumIdApplyPA certificate (Sum.inl a:α⊕β)'))
for(const name of ['inr','symm_inr'])cases.push(c('OrderIso.sumDualDistrib_'+name,a2+'(b:β),sumIdCF (Sum.inr b:α⊕β)=Sum.inr b','α β inst1 inst2 b','exact sumIdApplyPA certificate (Sum.inr b:α⊕β)'))
cases.push(
c('OrderIso.sumLexDualAntidistrib_inl',a2+'(a:α),sumSwapCF (Sum.inl a:α⊕β)=Sum.inr a','α β inst1 inst2 a','exact sumSwapApplyPA certificate (.left a)'),
c('OrderIso.sumLexDualAntidistrib_inr',a2+'(b:β),sumSwapCF (Sum.inr b:α⊕β)=Sum.inl b','α β inst1 inst2 b','exact sumSwapApplyPA certificate (.right b)'),
c('OrderIso.sumLexDualAntidistrib_symm_inl',a2+'(b:β),sumSwapCF (Sum.inl b:β⊕α)=Sum.inr b','α β inst1 inst2 b','exact sumSwapApplyPA certificate (.left b)'),
c('OrderIso.sumLexDualAntidistrib_symm_inr',a2+'(a:α),sumSwapCF (Sum.inr a:β⊕α)=Sum.inl a','α β inst1 inst2 a','exact sumSwapApplyPA certificate (.right a)'),
c('OrderIso.sumLexEmpty_apply_inl',a2+'[IsEmpty β] (a:α),sumEmptyCF (Sum.inl a:α⊕β)=a','α β inst1 inst2 empty a','exact Sum.inl.inj (sumEmptyGraphPA certificate (Sum.inl a:α⊕β))'),
c('OrderIso.emptySumLex_apply_inr',a2+'[IsEmpty β] (a:α),emptySumCF (Sum.inr a:β⊕α)=a','α β inst1 inst2 empty a','exact Sum.inr.inj (emptySumGraphPA certificate (Sum.inr a:β⊕α))'),
c('WithBot.orderIsoPUnitSumLex_bot','∀ {α:Type u} [LE α],botCF.{u,v} (none:Option α)=Sum.inl PUnit.unit','α inst','exact botApplyPA certificate (.bot PUnit.unit)'),
c('WithBot.orderIsoPUnitSumLex_toLex','∀ {α:Type u} [LE α] (a:α),botCF.{u,v} (some a)=Sum.inr a','α inst a','exact botApplyPA certificate (.val a)'),
c('WithBot.orderIsoPUnitSumLex_symm_inl','∀ {α:Type u} [LE α] (x:PUnit.{v+1}),botInvCF (Sum.inl x:PUnit.{v+1}⊕α)=none','α inst x','exact botInvApplyPA certificate (.bot x)'),
c('WithBot.orderIsoPUnitSumLex_symm_inr','∀ {α:Type u} [LE α] (a:α),botInvCF (Sum.inr a:PUnit.{v+1}⊕α)=some a','α inst a','exact botInvApplyPA certificate (.val a)'),
c('WithTop.orderIsoSumLexPUnit_top','∀ {α:Type u} [LE α],topCF.{u,v} (none:Option α)=Sum.inr PUnit.unit','α inst','exact topApplyPA certificate (.top PUnit.unit)'),
c('WithTop.orderIsoSumLexPUnit_toLex','∀ {α:Type u} [LE α] (a:α),topCF.{u,v} (some a)=Sum.inl a','α inst a','exact topApplyPA certificate (.val a)'),
c('WithTop.orderIsoSumLexPUnit_symm_inr','∀ {α:Type u} [LE α] (x:PUnit.{v+1}),topInvCF (Sum.inr x:α⊕PUnit.{v+1})=none','α inst x','exact topInvApplyPA certificate (.top x)'),
c('WithTop.orderIsoSumLexPUnit_symm_inl','∀ {α:Type u} [LE α] (a:α),topInvCF (Sum.inl a:α⊕PUnit.{v+1})=some a','α inst a','exact topInvApplyPA certificate (.val a)')
)
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sum-projection-graph',sharedReceipt:'sumtag-core',host,cases,description:'Complete finite tagged native projection graphs (nested associativity and reversal, empty-side projection and Option/WithBot/WithTop equivalence), PA two-tag totality and distinctness used at every graph interpretation, actual normalized kernel equality of pointwise source types.'})
