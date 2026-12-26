
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeBoolDecisionGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Bool.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeBoolDecision\n'
const c=(source,type,intro,proof)=>['bool_decision_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Bool.decide_iff','p inst','exact decTruePA certificate p'),
c0('Bool.decide_true','p inst h','exact (decTruePA certificate p).mpr h'),
c0('Bool.of_decide_true','p inst h','exact (decTruePA certificate p).mp h'),
c0('Bool.decide_false_iff','p inst','exact decFalsePA certificate p'),
c0('Bool.decide_false','p inst h','exact (decFalsePA certificate p).mpr h'),
c0('Bool.of_decide_false','p inst h','exact (decFalsePA certificate p).mp h'),
c0('Bool.decide_congr','p q inst1 inst2 h','exact decCongrPA certificate p q h')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'bool-decision-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native Bool decision bit tags, PA exhaustiveness and distinctness for reflected true/false, decision congruence without Prop extensionality.'})
