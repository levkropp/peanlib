import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0]+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+arith+'\n'+read('survey/ScopeWalkLength.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkLength\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_len_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('length_append',null,`intro V G a b z p q
exact walkAppendLengthPA ${R} p q`),
c('length_concat',null,`intro V G a b z p h
exact walkAppendLengthPA ${R} p (Walk.cons h Walk.nil)`),
c('length_reverseAux',null,`intro V G a b z p q
exact walkReverseAuxLengthPA ${R} p q`),
c('length_reverse',null,`intro V G a b p
exact walkReverseLengthPA ${R} p`),
c('length_support',null,`intro V G a b p
exact walkSupportLengthPA ${R} p`),
c('length_darts',null,`intro V G a b p
exact walkDartsLengthPA ${R} p`),
c('length_edges',null,`intro V G a b p
exact walkEdgesLengthPA ${R} p`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_0a2929b959e9b4b4',cohort:'walk-length',sharedReceipt:'function-iterate-arithmetic',host,cases,description:'Actual inductive finite graph walk length, support/dart/edge tally, append and reverse; verified PA successor/addition laws under finite structural induction, no arbitrary graph connectivity.'})
