import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const ar=read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean')
const prevType=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',prevType(ar))+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Data.Stream.Init\nimport Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',prevType(br)):x}).join('\n')+'\n'+graph+'\n'+read('survey/ScopeStreamTake.lean.inc')+'\n'+read('survey/ScopeStreamTakeFurther.lean.inc')+"\nuniverse u v\nopen Stream' Peanlib.StreamTake Peanlib.StreamTakeFurther\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'."+name;return ['stream_takef_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('take_take',null,`intro α s m n
exact takeTakePA ${R} s m n`),
c('take_drop',null,`intro α m n a
exact takeDropPA ${R} a m n`),
c('take_prefix_take_left',null,`intro α m n a h
exact takePrefixPA ${R} a m n h`),
c('take_prefix',null,`intro α m n a
exact takePrefixIffPA ${R} a m n`),
c('take_append_of_le_length',null,`intro α n x a h
exact appendTakeBoundPA ${R} x a n h`),
c('append_left_injective',null,`intro α x y a b h hl
exact appendLeftInjectivePA ${R} x y a b h hl`),
c('map_take',null,`intro α β n a f
exact mapTakePA ${R} a f n`)
]
await groupedCohort({stage:process.argv[2],taskId:'streamtake_6c86dbabaa3efc95',cohort:'stream-take-further',sharedReceipt:'stream-take',host,cases,description:'Actual finite list prefix composition of native streams, exact bounded take/drop and map, finite-list injectivity obtained from stream equality premise without using function extensionality, checked PA bound and addition replay.'})
