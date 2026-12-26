import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const wc=p(read('survey/finite-data/walk-index/receipt/Replay.lean'))
const pc=p(read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkPathFinite.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkPathFinite\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'

const cases=[
c('isTrail_append',null,`intro V G a b d p q
exact trailAppendPA ${R} p q`),
c('IsTrail.of_append_left',null,`intro V G a b d p q h
exact ((trailAppendPA ${R} p q).mp h).1`),
c('IsTrail.of_append_right',null,`intro V G a b d p q h
exact ((trailAppendPA ${R} p q).mp h).2.1`),
c('IsPath.of_append_left',null,`intro V G a b d p q h
exact pathAppendLeftPA ${R} p q h`),
c('IsPath.of_append_right',null,`intro V G a b d p q h
exact pathAppendRightPA ${R} p q h`),
c('isTrail_of_isSubwalk',null,`intro V G a b d e p q h hq
exact trailSubwalkPA ${R} h hq`),
c('isPath_of_isSubwalk',null,`intro V G a b d e p q h hq
exact pathSubwalkPA ${R} h hq`),
c('IsPath.take',null,`intro V G a b p h n
exact pathTakePA ${R} h n`),
c('IsPath.drop',null,`intro V G a b p h n
exact pathDropPA ${R} h n`),
c('IsPath.take_of_take',null,`intro V G a b n k p h hle
exact pathNestedTakePA ${R} h hle`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-path-finite',sharedReceipt:'walk-index',host,cases,description:'Actual finite trail/path predicates via native support and ordered edge lists. PA finite split/reconstruction, subwalk witnesses and bounded take composition transport nodup and disjointness without any nominal quotient equality inference.'})
