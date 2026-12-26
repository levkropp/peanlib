import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('getVert_reverse',null,`intro V G a b p i
exact reverseVertPA ${R} p i`),
c('support_reverse',null,`intro V G a b p
exact supportReversePA ${R} p`),
c('reverse_reverse',null,`intro V G a b p
exact walkReverseTwicePA ${R} p`),
c('reverse_append',null,`intro V G a b z p q
exact walkReverseAppendPA ${R} p q`),
c('reverse_cons',null,`intro V G a b z h p
exact walkReverseConsPA ${R} h p`),
c('reverse_injective',null,`intro V G a b p q h
exact (walkReverseTwicePA ${R} p).symm.trans ((congrArg Walk.reverse h).trans (walkReverseTwicePA ${R} q))`),
c('reverse_surjective',null,`intro V G a b p
exact ⟨p.reverse,walkReverseTwicePA ${R} p⟩`),
c('reverse_bijective',null,`intro V G a b
exact ⟨fun {p q} h=>(walkReverseTwicePA ${R} p).symm.trans ((congrArg Walk.reverse h).trans (walkReverseTwicePA ${R} q)),fun p=>⟨p.reverse,walkReverseTwicePA ${R} p⟩⟩`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-reverse',sharedReceipt:'walk-index',host,cases,description:'Actual finite reversed graph walk via certified complement index subtraction, native finite vertex support reconstruction, and dependent finite walk equality.'})
