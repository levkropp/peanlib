import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('drop_length',null,`intro V G a b p n
exact walkDropLenPA ${R} p n`),
c('take_length',null,`intro V G a b p n
exact walkTakeLenPA ${R} p n`),
c('length_tail',null,`intro V G a b p
exact walkDropLenPA ${R} p 1`),
c('getVert_of_length_le',null,`intro V G a b p i h
exact walkEndpointPA ${R} p i h`),
c('getVert_length',null,`intro V G a b p
exact walkEndpointPA ${R} p p.length (Nat.le_refl _)`),
c('getVert_append',null,`intro V G a b z p q i
exact walkAppendVertPA ${R} p q i`),
c('drop_getVert',null,`intro V G a b p n m
exact walkDropVertPA ${R} p n m`),
c('take_getVert',null,`intro V G a b p n m
exact walkTakeVertPA ${R} p n m`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-index',host,cases,description:'Actual dependent finite graph walk truncation and vertex read arithmetic: independently checked PA bounded minimum and truncated subtraction graphs, addition and finite indexed structural induction.'})
