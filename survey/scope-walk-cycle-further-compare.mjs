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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+read('survey/ScopeWalkPathFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathDecompose.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathIndex.lean.inc')+'\n'+read('survey/ScopeWalkCycleIndex.lean.inc')+'\n'+read('survey/ScopeWalkCycleFurther.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkPathFinite Peanlib.WalkPathDecompose Peanlib.WalkPathIndex Peanlib.WalkCycleIndex Peanlib.WalkCycleFurther\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'




const cPath=(name,type,proof)=>{const source="SimpleGraph.Path."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const cases=[
c('IsCycle.count_support',null,`intro V G a inst p hp
exact cycleCountEndpointPA ${R} hp`),
c('IsCycle.count_support_of_mem',null,`intro V G x a inst p hp hx hne
exact cycleCountOtherPA ${R} hp hx hne`),
c('IsCycle.nodup_dropLast_support',null,`intro V G a p hp
exact cycleDropLastNodupPA ${R} hp`),
c('IsCycle.isPath_of_append_left',null,`intro V G a b p q hn hc
exact cycleAppendLeftPathPA ${R} hn hc`),
c('IsCycle.isPath_of_append_right',null,`intro V G a b p q hn hc
exact cycleAppendRightPathPA ${R} hn hc`),
c('cons_isCycle_iff',null,`intro V G a b p h
exact cycleConsIffPA ${R} p h`),
cPath('count_support_eq_one',null,`intro V G inst a b x p h
exact nodupCountOnePA ${R} x p.val.support p.property.support_nodup h`),
cPath('loop_eq',`∀ {V:Type u} {G:SimpleGraph V} {a:V} (p:G.Path a a),p=pathNilCF`,`intro V G a p
exact pathLoopEqPA ${R} p`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-cycle-further',sharedReceipt:'walk-find',host,cases,description:'Actual finite cycle vertex counts, proper subwalk path closure on both sides, cycle cons law with the explicit native edge freshness premise, and finite Path subtype loop roundtrip. PA finite tally, bounds, shifted reads and cancellation; no inferred equality of unordered edge representatives.'})
