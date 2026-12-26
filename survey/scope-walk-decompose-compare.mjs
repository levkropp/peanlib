import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('ext_support',null,`intro V G a b p q h
exact walkExtSupportPA ${R} p q h`),
c('take_of_length_le',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {n:Nat} {p:G.Walk a b} (h:p.length≤n),p.take n=p.copy rfl (walkEndpointPA ${R} p n h).symm`,`intro V G a b n p h
exact takeAllWalkPA ${R} p n h`),
c('take_take',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat),(p.take n).take m=(p.take (min n m)).copy rfl (walkTakeVertPA ${R} p n m).symm`,`intro V G a b p n m
exact takeTakeWalkPA ${R} p n m`),
c('append_take_drop_eq',null,`intro V G a b p n
exact appendTakeDropWalkPA ${R} p n`),
c('drop_drop',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat),(p.drop n).drop m=(p.drop (n+m)).copy (walkDropVertPA ${R} p n m).symm rfl`,`intro V G a b p n m
exact dropDropWalkPA ${R} p n m`),
c('drop_add_eq',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat),p.drop (n+m)=((p.drop n).drop m).copy (walkDropVertPA ${R} p n m) rfl`,`intro V G a b p n m
exact dropAddWalkPA ${R} p n m`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-decompose',sharedReceipt:'walk-index',host,cases,description:'Actual finite walk identity/decomposition by native finite support reconstruction, checked PA clamped take/drop and truncated addition/minimum arithmetic; no graph connectivity or quotient extensionality.'})
