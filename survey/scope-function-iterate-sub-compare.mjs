import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const baseReplay=read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'),base=baseReplay.slice(baseReplay.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const host='import Mathlib.Logic.Function.Iterate\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+read('survey/ScopeFunctionIterateGraph.lean.inc').replace('type_of% Replay.exportedNegative',base)+'\n'+read('survey/ScopeFunctionIterateFurther.lean.inc')+'\n'+read('survey/ScopeFunctionIterateSub.lean.inc')+'\nuniverse u v w\nopen Peanlib.FunctionIterate\n'
const c=(source,proof)=>['function_iterate_sub_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Function.iterate_pred_comp_of_pos',`intro α f n h
exact itPredCompPA ${R} f h`),
c('Function.comp_iterate_pred_of_pos',`intro α f n h
exact itCompPredPA ${R} f h`),
c('Function.iterate_cancel',`intro α f m n a hf ha
exact itCancelPA ${R} hf ha`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_sub_807020b88b1d4d3b',cohort:'function-iterate-sub',host,cases,description:'Actual native finite iteration subtraction, pred composition and injective cancellation via first-order PA truncated-subtraction graph, index-sum arithmetic and constructive finite iteration laws.'})
