import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkReverseDarts.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkReverseDarts\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('darts_reverse',null,`intro V G a b p
exact dartsReversePA ${R} p`),
c('mem_darts_reverse',null,`intro V G a b d p
exact memDartsReversePA ${R} p d`),
c('snd_reverse',null,`intro V G a b p
exact reverseVertPA ${R} p 1`),
c('penultimate_reverse',null,`intro V G a b p
exact penultimateReversePA ${R} p`),
c('penultimate_concat',null,`intro V G a b z p h
exact penultimateConcatPA ${R} p h`),
c('reverse_concat',null,`intro V G a b z p h
exact walkReverseAppendPA ${R} p (Walk.cons h Walk.nil)`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-reverse-darts',sharedReceipt:'walk-index',host,cases,description:'Actual finite oriented dart sequence reversal and endpoint consequences by certified PA complementary index, full dart coordinate reconstruction; no unordered edge quotient swap credited.'})
