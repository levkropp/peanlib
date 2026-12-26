
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeBoolDecisionGraph','ScopeBoolEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Bool.Basic\nimport Mathlib.Logic.Equiv.Bool\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeBoolDecision Peanlib.ScopeBoolEquiv\n'
const c=(source,type,intro,proof)=>['bool_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Bool.not_bijective','', 'exact ⟨bNotInjPA certificate,bNotSurjPA certificate⟩'),
c0('Bool.not_injective','a b h','exact bNotInjPA certificate h'),
c0('Bool.not_surjective','b','exact bNotSurjPA certificate b'),
c0('Bool.not_leftInverse','b','exact bNotInvPA certificate b'),
c0('Bool.not_rightInverse','b','exact bNotInvPA certificate b'),
c0('Bool.not_hasLeftInverse','','exact ⟨Bool.not,bNotInvPA certificate⟩'),
c0('Bool.not_hasRightInverse','','exact ⟨Bool.not,bNotInvPA certificate⟩')
].map(c=>{c[3]=c[3].replace('  intro \n','');return c})
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'bool-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual Boolean complement equivalence, PA bit complement equation and cancellation proving involution, injectivity and surjectivity without extensionality.'})
