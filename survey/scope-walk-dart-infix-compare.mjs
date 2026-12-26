import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkDartInfix.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkDartInfix\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('isSubwalk_iff_darts_isInfix',null,`intro V G a b d e p q h
exact dartSubwalkIffPA ${R} h`),
c('isSubwalk_toWalk_iff_mem_darts',null,`intro V G a b d e p h
exact oneWalkSubwalkPA ${R} p h`),
c('isSubwalk_toWalk_adj_iff_mem_darts',null,`intro V G a b d p
exact oneWalkSubwalkPA ${R} p d.adj`),
c('adj_of_infix_support',null,`intro V G a b d e p h
exact supportPairAdjPA ${R} p h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-dart-infix',sharedReceipt:'walk-index',host,cases,description:'Full actual finite oriented dart infix iff subwalk for nonempty walks: checked PA bounded dart offsets recover adjacent vertex reads, reconstruct exact support slice and dependent subwalk. Single-dart membership and consecutive vertex adjacency.'})
