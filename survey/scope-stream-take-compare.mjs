import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const ar=read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean')
const prevType=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',prevType(ar))+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Data.Stream.Init\nimport Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',prevType(br)):x}).join('\n')+'\n'+graph+'\n'+read('survey/ScopeStreamTake.lean.inc')+"\nuniverse u v\nopen Stream' Peanlib.StreamTake\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Stream'."+name;return ['stream_take_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('getElem?_take',`∀ {α:Type u} {s:Stream' α} {k n:Nat}, k<n→(s.take n).rotGetOpt k=some (s.get k)`,`intro α s k n h
exact readSomePA ${R} s h`),
c('getElem?_take_succ',`∀ {α:Type u} (n:Nat) (s:Stream' α),(s.take (n+1)).rotGetOpt n=some (s.get n)`,`intro α n s
exact readSomePA ${R} s (Nat.lt_succ_self n)`),
c('length_take',null,`intro α n s
exact lengthTakePA ${R} s n`),
c("take_succ'",null,`intro α s n
exact takeSuccPA ${R} s n`),
c('concat_take_get',null,`intro α n s
exact (takeSuccPA ${R} s n).symm`),
c('dropLast_take',null,`intro α n s
exact takeDropLastPA ${R} s n`),
c('take_add',null,`intro α m n s
exact takeAddPA ${R} s m n`),
c('append_take',null,`intro α n x a
exact appendTakePA ${R} x a n`),
c('get_append_left',null,`intro α n x a h
exact appendReadLeftPA ${R} x a n h`),
c('get_append_right',null,`intro α n x a
exact appendReadRightPA ${R} x a n`),
c('get_append_length',null,`intro α x a
exact appendReadRightPA ${R} x a 0`),
c('take_get',null,`intro α m n a h
exact getTakePA ${R} a h`)
]
await groupedCohort({stage:process.argv[2],taskId:'streamtake_6c86dbabaa3efc95',cohort:'stream-take',host,cases,description:'Actual Stream finite take/list prefix, append and index read arithmetic, combined current PA bounded index comparison and addition recurrence proof, without arbitrary stream extensional equality.'})
