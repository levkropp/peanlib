import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Function.Iterate\nimport Replay\n'+read('survey/ScopeFunctionIterateGraph.lean.inc')+'\nuniverse u v w\nopen Peanlib.FunctionIterate\n'
const c=(source,proof)=>['function_iterate_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]
const R='Replay.exportedNegative'
const cases=[
c('Function.iterate_add',`intro α f m n
exact itAdd ${R} f m n`),
c('Function.iterate_add_apply',`intro α f m n x
exact itAddApply ${R} f m n x`),
c('Function.iterate_mul',`intro α f m n
exact itMul ${R} f m n`),
c("Function.iterate_succ'",`intro α f n
exact itRight ${R} f n`),
c("Function.iterate_succ_apply'",`intro α f n x
exact itRightApply ${R} f n x`),
c('Function.iterate_comm',`intro α f m n
exact itIndexComm ${R} f m n`),
c('Function.iterate_commute',`intro α m n f
exact itIndexComm ${R} f m n`),
c('Function.Commute.iterate_self',`intro α f n
exact itSameComm ${R} f n 1`),
c('Function.Commute.self_iterate',`intro α f n
exact itSameComm ${R} f 1 n`),
c('Function.Commute.iterate_iterate_self',`intro α f m n
exact itSameComm ${R} f m n`),
c('Function.iterate_fixed',`intro α f x h n
exact itFixed ${R} h n`),
c('Function.Injective.iterate',`intro α f h n
exact itInjective ${R} h n`),
c('Function.Surjective.iterate',`intro α f h n
exact itSurjective ${R} h n`),
c('Function.Bijective.iterate',`intro α f h n
exact ⟨itInjective ${R} h.1 n,itSurjective ${R} h.2 n⟩`),
c('Function.LeftInverse.iterate',`intro α f g h n
exact itLeftInverse ${R} h n`),
c('Function.RightInverse.iterate',`intro α f g h n
exact itLeftInverse ${R} h n`),
c('Function.Semiconj.iterate_right',`intro α β f ga gb h n
exact itSemi ${R} h n`),
c('Function.Semiconj.iterate_left',`intro α f g h n k
exact itSemiLeft ${R} h n k`),
c('Function.Commute.iterate_right',`intro α f g h n
exact itSemi ${R} h n`),
c('Function.Commute.iterate_left',`intro α f g h n
exact itCommLeft ${R} h n`),
c('Function.Commute.iterate_iterate',`intro α f g h m n
exact itCommBoth ${R} h m n`),
c('Function.Commute.iterate_eq_of_map_eq',`intro α f g h n x hx
exact itCommEq ${R} h n hx`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_0a2929b959e9b4b4',cohort:'function-iterate-arithmetic',host,cases,description:'Actual arbitrary native finite iteration with PA index addition, multiplication, associativity and commutation; recursive state-transition proofs, finite iteration composition and whole-function equalities established by constructive induction without funext.'})
