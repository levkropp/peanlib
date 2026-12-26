
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair\n'
const c=(source,type,intro,proof)=>['prod_pair_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]

const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Prod.swap_eq_iff_eq_swap','α β x y','exact pairSwapIffPA certificate x y'),
c0('Prod.mk.eta','α β p','exact pairEtaPA certificate p'),
c0("Prod.forall'",'α β p','exact pairForallPA certificate p'),
c0("Prod.exists'",'α β p','exact pairExistsPA certificate p'),
c0("Prod.map_apply'",'α β γ δ f g p','exact pairMapPA certificate f g p'),
c0('Prod.mk_inj','α β a₁ a₂ b₁ b₂','exact pairEqPA certificate (a₁,b₁) (a₂,b₂)'),
c0('Prod.mk_right_injective','α β a b₁ b₂ h','exact (pairEqPA certificate (a,b₁) (a,b₂)).mp h |>.2'),
c0('Prod.mk_left_injective','α β b a₁ a₂ h','exact (pairEqPA certificate (a₁,b) (a₂,b)).mp h |>.1'),
c0('Prod.mk_right_inj','α β a b₁ b₂','exact ⟨fun h=>(pairEqPA certificate (a,b₁) (a,b₂)).mp h |>.2,fun h=>pairFromComponentsPA certificate _ _ rfl h⟩'),
c0('Prod.mk_left_inj','α β a₁ a₂ b','exact ⟨fun h=>(pairEqPA certificate (a₁,b) (a₂,b)).mp h |>.1,fun h=>pairFromComponentsPA certificate _ _ h rfl⟩'),
c0('Prod.fst_surjective','α β inst','exact pairFstSurjPA certificate'),
c0('Prod.snd_surjective','α β inst','exact pairSndSurjPA certificate'),
c0('Prod.fst_injective','α β inst','exact pairFstInjPA certificate'),
c0('Prod.snd_injective','α β inst','exact pairSndInjPA certificate'),
c0('Prod.swap_leftInverse','α β p','exact pairSwapInvPA certificate p'),
c0('Prod.swap_rightInverse','α β p','exact pairSwapInvPA certificate p'),
c0('Prod.swap_injective','α β','exact pairSwapInjPA certificate'),
c0('Prod.swap_surjective','α β','exact pairSwapSurjPA certificate'),
c0('Prod.swap_bijective','α β','exact ⟨pairSwapInjPA certificate,pairSwapSurjPA certificate⟩'),
c0('Function.Semiconj.swap_map','α β f g','exact pairSwapSemiconjPA certificate f g'),
c0('Prod.eq_iff_fst_eq_snd_eq','α β p q','exact pairEqPA certificate p q'),
c0('Prod.fst_eq_iff','α β p a','exact pairFstEqIffPA certificate p a'),
c0('Prod.snd_eq_iff','α β p b','exact pairSndEqIffPA certificate p b')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'prod-pair-graph',sharedReceipt:'sumtag-core',host,cases,description:'Native finite two-cell product representation using PA bit-bound totality and both tagged projections, reconstructs equality and verifies swap/inverse, map, component injectivity/surjectivity and finite pair predicate transport.'})
