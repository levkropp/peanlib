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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+read('survey/ScopeWalkPathFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathDecompose.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathIndex.lean.inc')+'\n'+read('survey/ScopeWalkCycleIndex.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkPathFinite Peanlib.WalkPathDecompose Peanlib.WalkPathIndex Peanlib.WalkCycleIndex\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'



const cases=[
c('IsCycle.getVert_injOn',null,`intro V G a p hp i hi j hj e
exact cycleIndexInjPA ${R} hp i j hi hj e`),
c("IsCycle.getVert_injOn'",null,`intro V G a p hp i hi j hj e
exact cycleIndexInjBeforePA ${R} hp i j hi hj e`),
c('IsCycle.getVert_endpoint_iff',null,`intro V G a i p hp hi
exact cycleEndpointPA ${R} hp i hi`),
c('IsCycle.isPath_tail',null,`intro V G a p hp
exact cycleTailPathPA ${R} hp`),
c('IsCycle.isPath_dropLast',null,`intro V G a p hp
exact cycleDropLastPathPA ${R} hp`),
c('IsCycle.isPath_drop',null,`intro V G a n p hp hn
exact cycleDropPathPA ${R} hp n hn`),
c('IsCycle.isPath_take',null,`intro V G a n p hp hn
exact cycleTakeStrictPA ${R} hp n hn`),
c('IsCycle.isPath_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {a x:V} [DecidableEq V] {p:G.Walk a a} (hp:p.IsCycle) (h:x∈p.support),(takeUntilCF p x h).IsPath`,`intro V G a x inst p hp h
exact cycleTakeUntilPathPA ${R} hp h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-cycle-index',sharedReceipt:'walk-find',host,cases,description:'Native finite cycle index uniqueness on both half-open endpoint ranges and endpoint characterization; strict finite prefixes and positive suffixes are paths via actual PA bounded arithmetic and complete native list read/Nodup semantics. No quotient-based cycle minimum length claim.'})
