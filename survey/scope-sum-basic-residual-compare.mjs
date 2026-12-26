
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeSumBasicResidual']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeSumBasicResidual\n'
const c=(source,type,intro,proof)=>['sum_basic_residual_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]

const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Sum.inl_injective','α β a b h','exact inlInjPA certificate h'),
c0('Sum.inr_injective','α β a b h','exact inrInjPA certificate h'),
c0('Sum.sum_rec_congr','α β P f g x y h','exact sumRecCongrPA certificate P f g h'),
c0('Sum.update_inl_apply_inl','α β γ inst1 inst2 f i j x','exact sumUpdateLeftPA certificate f i j x'),
c0('Sum.update_inr_apply_inr','α β γ inst1 inst2 f i j x','exact sumUpdateRightPA certificate f i j x'),
c0("Sum.update_inl_apply_inl'",'α β γ inst1 inst2 f i x j','exact sumUpdateLeftPA certificate f i j x'),
c0("Sum.update_inr_apply_inr'",'α β γ inst1 inst2 f i x j','exact sumUpdateRightPA certificate f i j x'),
c0('Function.Injective.sumElim','α β γ f g hf hg cross','exact sumElimInjPA certificate f g hf hg cross'),
c('Function.Injective.sumMap','∀ {α:Type u} {α₁:Type w} {β:Type v} {β₁:Type z} {f:α→β} {g:α₁→β₁},Function.Injective f→Function.Injective g→Function.Injective (Sum.map f g)','α α₁ β β₁ f g hf hg','exact sumMapInjPA certificate f g hf hg'),
c('Function.Surjective.sumMap','∀ {α:Type u} {α₁:Type w} {β:Type v} {β₁:Type z} {f:α→β} {g:α₁→β₁},Function.Surjective f→Function.Surjective g→Function.Surjective (Sum.map f g)','α α₁ β β₁ f g hf hg','exact sumMapSurjPA certificate f g hf hg'),
c('Function.Bijective.sumMap','∀ {α:Type u} {α₁:Type w} {β:Type v} {β₁:Type z} {f:α→β} {g:α₁→β₁},Function.Bijective f→Function.Bijective g→Function.Bijective (Sum.map f g)','α α₁ β β₁ f g hf hg','exact sumMapBijPA certificate f g hf hg'),
c0('Sum.elim_injective','α β γ f g','exact sumElimIffPA certificate f g'),
c0('Sum.map_injective','α β γ δ f g','exact sumMapInjIffPA certificate f g'),
c0('Sum.map_surjective','α β γ δ f g','exact sumMapSurjIffPA certificate f g'),
c0('Sum.map_bijective','α β γ δ f g','exact sumMapBijIffPA certificate f g'),
c0('PSum.inl_injective','α β a b h','exact psumInlPA certificate h'),
c0('PSum.inr_injective','α β a b h','exact psumInrPA certificate h')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sum-basic-residual',sharedReceipt:'sumtag-core',host,cases,description:'Native full two-tag sum and Sort-polymorphic PSum injections, dependent update cast and recursor congruence, map/elim injectivity/surjectivity structural constraints through PA bounded tag disjointness and decoding.'})
