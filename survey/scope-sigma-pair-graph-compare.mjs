
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair\n'
const c=(source,type,intro,proof)=>['sigma_pair_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Sigma.mk.inj_iff','α β a₁ a₂ b₁ b₂','exact sigmaEqIffPA certificate (Sigma.mk a₁ b₁) (Sigma.mk a₂ b₂)'),
c0('Sigma.eta','α β x','exact sigmaEtaPA certificate x'),
c0('Sigma.eq','α β p q h e','exact sigmaTransportPA certificate h e'),
c0('Function.eq_of_sigmaMk_comp','α β γ inst a b f g h','exact sigmaFunctionEqPA certificate h'),
c0('Sigma.subtype_ext','α β p x y h1 h2','exact sigmaSubtypePA certificate h1 h2'),
c0("Sigma.exists'",'α β p','exact sigmaExistsPA certificate p'),
c0("Sigma.forall'",'α β p','exact sigmaForallPA certificate p'),
c0('sigma_mk_injective','α β a x y h','exact sigmaMkInjPA certificate h'),
c0('Sigma.fst_surjective','α β inst','exact sigmaFstSurjPA certificate inst'),
c0('Sigma.fst_surjective_iff','α β','exact sigmaFstSurjIffPA certificate'),
c0('Sigma.fst_injective','α β inst','exact sigmaFstInjPA certificate inst'),
c0('Sigma.fst_injective_iff','α β','exact sigmaFstInjIffPA certificate'),
c0('Sigma.map_mk','α₁ α₂ β₁ β₂ f g a b','exact sigmaMapMkPA certificate f g a b'),
c0('Function.Injective.sigma_map','α₁ α₂ β₁ β₂ f g hf hg','exact sigmaMapInjPA certificate f g hf hg'),
c0('Function.Injective.of_sigma_map','α₁ α₂ β₁ β₂ f g h a','exact sigmaMapFiberInjPA certificate f g h a'),
c0('Function.Injective.sigma_map_iff','α₁ α₂ β₁ β₂ f g hf','exact sigmaMapInjIffPA certificate f g hf'),
c0('Function.Surjective.sigma_map','α₁ α₂ β₁ β₂ f g hf hg','exact sigmaMapSurjPA certificate f g hf hg'),
c0('Prod.fst_toSigma','α β p','exact prodToSigmaFstPA certificate p'),
c0('Prod.snd_toSigma','α β p','exact prodToSigmaSndPA certificate p'),
c0('Prod.toSigma_mk','α β a b','exact prodToSigmaMkPA certificate a b'),
c0('Prod.toSigma_injective','α β','exact prodToSigmaInjPA certificate'),
c0('Prod.toSigma_inj','α β p q','exact ⟨fun h=>prodToSigmaInjPA certificate h,fun h=>congrArg Prod.toSigma h⟩'),
c0('PSigma.elim_val','α β γ f a b','exact psigmaElimPA certificate f a b'),
c0('PSigma.mk.inj_iff','α β a₁ a₂ b₁ b₂','exact psigmaEqIffPA certificate (PSigma.mk a₁ b₁) (PSigma.mk a₂ b₂)'),
c0('PSigma.subtype_ext','α β p x y h1 h2','exact psigmaSubtypePA certificate h1 h2')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sigma-pair-graph',sharedReceipt:'sumtag-core',host,cases,description:'Native dependent Sigma and Sort-polymorphic PSigma two-slot PA graph, reconstructing equality from base equality and transported heterogeneous payload, actual dependent maps/projections, fiber injectivity and witnessed surjectivity.'})
