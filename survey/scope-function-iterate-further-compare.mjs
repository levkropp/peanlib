import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Function.Iterate\nimport Replay\n'+read('survey/ScopeFunctionIterateGraph.lean.inc')+'\n'+read('survey/ScopeFunctionIterateFurther.lean.inc')+'\nuniverse u v w\nopen Peanlib.FunctionIterate\n'
const c=(source,proof)=>['function_iterate_further_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Function.iterate_id',`intro α n
exact itId ${R} n`),
c('Function.iterate_invariant',`intro α β f g h n
exact itInvariant ${R} h n`),
c('Function.Semiconj₂.iterate',`intro α f op h n
exact itSemi2 ${R} h n`),
c('Function.iterate_add_eq_iterate',`intro α f m n a h
exact itAddEq ${R} h`),
c('Function.iterate_cancel_of_add',`intro α f m n a h e
exact (itAddEq ${R} h).mp e`),
c('List.foldl_const',`intro α β f a l
exact itFoldl ${R} f a l`),
c('List.foldr_const',`intro α β f a l
exact itFoldr ${R} f a l`),
c('Pi.map_iterate',`intro ι α f n
exact itPi ${R} f n`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_0a2929b959e9b4b4',cohort:'function-iterate-further',sharedReceipt:'function-iterate-arithmetic',host,cases,description:'Actual arbitrary native finite iteration with PA index addition, multiplication, associativity and commutation; recursive state-transition proofs, finite iteration composition and whole-function equalities established by constructive induction without funext.'})
