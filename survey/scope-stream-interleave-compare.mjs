import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0]+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Data.Stream.Init\nimport Replay\n'+graph+'\n'+read('survey/ScopeStreamInterleave.lean.inc')+"\nuniverse u\nopen Stream' Peanlib.StreamInterleave\n").replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="Stream'."+name;return ['stream_inter_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('get_interleave_left',null,`intro α n s t
exact interLeftPA ${R} n s t`),
c('get_interleave_right',null,`intro α n s t
exact interRightPA ${R} n s t`),
c('get_even',null,`intro α n s
exact evenReadPA ${R} n s`),
c('get_odd',null,`intro α n s
exact oddReadPA ${R} n s`),
c('mem_interleave_left',null,`intro α a s t h
exact interMemLeftPA ${R} s t h`),
c('mem_interleave_right',null,`intro α a s t h
exact interMemRightPA ${R} s t h`),
c('mem_of_mem_even',null,`intro α a s h
exact evenMemPA ${R} a s h`),
c('mem_of_mem_odd',null,`intro α a s h
exact oddMemPA ${R} a s h`),
c('get_drop',null,`intro α n m s
exact streamDropReadPA ${R} n m s`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_0a2929b959e9b4b4',cohort:'stream-interleave',sharedReceipt:'function-iterate-arithmetic',host,cases,description:'Actual Stream finite index interleaving, parity observations and shift through certified first-order PA multiplication/addition successor law over native finite state transitions; no stream extensionality.'})
