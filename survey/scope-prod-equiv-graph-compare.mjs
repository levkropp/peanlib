
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeProdEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Logic.Equiv.Prod\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeProdEquiv\n'
const c=(source,type,intro,proof)=>['prod_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const A='prodExtendCF'
const L='pairCongrLeftCF Replay.exportedNegative',R='pairCongrRightCF Replay.exportedNegative',S='pairSwapCF Replay.exportedNegative'
const cases=[
c('Equiv.Perm.prodExtendRight_apply_eq',`∀ {α:Type u} {β:Type v} [DecidableEq α] (a:α) (e:β≃β) (b:β),${A} a e (a,b)=(a,e.toFun b)`,'α β inst a e b','exact prodExtendEqPA certificate a e b'),
c('Equiv.Perm.prodExtendRight_apply_ne',`∀ {α:Type u} {β:Type v} [DecidableEq α] (e:β≃β) {a a':α} (_h:a'≠a) (b:β),${A} a e (a',b)=(a',b)`,'α β inst e a a1 h b','exact prodExtendNePA certificate a a1 e b h'),
c('Equiv.Perm.eq_of_prodExtendRight_ne',`∀ {α:Type u} {β:Type v} [DecidableEq α] {e:β≃β} {a a':α} {b:β},${A} a e (a',b)≠(a',b) → a'=a`,'α β inst e a a1 b h','exact prodExtendChangedPA certificate a a1 e b h'),
c('Equiv.Perm.fst_prodExtendRight',`∀ {α:Type u} {β:Type v} [DecidableEq α] (a:α) (e:β≃β) (p:α×β),(${A} a e p).fst=p.fst`,'α β inst a e p','exact prodExtendFstPA certificate a e p'),
c('Equiv.prodCongrLeft_trans_prodComm',`∀ {γ:Type u} {α:Type v} {β:Type w} (e:γ→α≃β),pairTransCF (${L} e) (${S} β γ)=pairTransCF (${S} α γ) (${R} e)`,'γ α β e','exact pairLeftCommPA certificate e'),
c('Equiv.prodCongrRight_trans_prodComm',`∀ {γ:Type u} {α:Type v} {β:Type w} (e:γ→α≃β),pairTransCF (${R} e) (${S} γ β)=pairTransCF (${S} γ α) (${L} e)`,'γ α β e','exact pairRightCommPA certificate e')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'prod-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual finite product fiber permutations and dependent factor congruence: PA bit branch and two-field equality graph, clean native equivalence inverses and swap composition.'})
