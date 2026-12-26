import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const ar=read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean')
const prevType=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',prevType(ar))+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Data.Stream.Init\nimport Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',prevType(br)):x}).join('\n')+'\n'+graph+'\n'+read('survey/ScopeStreamTake.lean.inc')+'\n'+read('survey/ScopeStreamInits.lean.inc')+"\nuniverse u v\nopen Stream' Peanlib.StreamTake Peanlib.StreamInits\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'."+name;return ['stream_inits_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('cons_get_inits_core',null,`intro α a n l s
exact consInitsReadPA ${R} a n l s`),
c('get_inits',null,`intro α n s
exact getInitsPA ${R} n s`),
c('mem_append_stream_right',null,`intro α a l s h
exact memAppendRightPA ${R} l h`),
c('mem_append_stream_left',null,`intro α a l s h
exact memAppendLeftPA ${R} s h`),
c('mem_cycle',null,`intro α a l h ha
exact memCyclePA ${R} h ha`)
]
await groupedCohort({stage:process.argv[2],taskId:'streamtake_6c86dbabaa3efc95',cohort:'stream-inits',sharedReceipt:'stream-take',host,cases,description:'Actual finite inits/cycle prefix and stream append membership via PA finite list/index bound arithmetic and native corecursor state transitions, without opaque stream equality.'})
