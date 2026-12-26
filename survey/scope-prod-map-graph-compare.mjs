
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeProdMapGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeProdMap\n'
const c=(source,type,intro,proof)=>['prod_map_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Function.Injective.prodMap','α β γ δ f g hf hg','exact prodMapInjPA certificate f g hf hg'),
c0('Function.Surjective.prodMap','α β γ δ f g hf hg','exact prodMapSurjPA certificate f g hf hg'),
c0('Function.Bijective.prodMap','α β γ δ f g hf hg','exact prodMapBijPA certificate f g hf hg'),
c0('Function.LeftInverse.prodMap','α β γ δ f₁ g₁ f₂ g₂ hf hg','exact prodMapLeftPA certificate f₁ g₁ f₂ g₂ hf hg'),
c0('Function.RightInverse.prodMap','α β γ δ f₁ g₁ f₂ g₂ hf hg','exact prodMapLeftPA certificate f₂ g₂ f₁ g₁ hf hg'),
c0('Function.Involutive.prodMap','α β f g hf hg','exact prodMapLeftPA certificate f g f g hf hg'),
c0('Prod.map_injective','α β γ δ ne1 ne2 f g','exact prodMapInjIffPA certificate f g'),
c0('Prod.map_surjective','α β γ δ ne1 ne2 f g','exact prodMapSurjIffPA certificate f g'),
c0('Prod.map_bijective','α β γ δ ne1 ne2 f g','exact prodMapBijIffPA certificate f g'),
c0('Prod.map_leftInverse','α β γ δ ne1 ne2 f₁ g₁ f₂ g₂','exact prodMapLeftIffPA certificate f₁ g₁ f₂ g₂'),
c0('Prod.map_rightInverse','α β γ δ ne1 ne2 f₁ g₁ f₂ g₂','exact prodMapLeftIffPA certificate f₂ g₂ f₁ g₁'),
c0('Prod.map_involutive','α β ne1 ne2 f g','exact prodMapLeftIffPA certificate f g f g')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'prod-map-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual finite two-coordinate map behavior with PA pair equality reconstruction, direct injective/surjective/bijective and left/right inverse/involution transport, including constructive Nonempty witnesses.'})
