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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+read('survey/ScopeWalkPathFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathDecompose.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathIndex.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkPathFinite Peanlib.WalkPathDecompose Peanlib.WalkPathIndex\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'


const cases=[
c('IsPath.getVert_injOn',null,`intro V G a b p hp i hi j hj e
exact pathIndexInjPA ${R} hp i j hi hj e`),
c('IsPath.getVert_eq_start_iff_of_not_nil',null,`intro V G a b i p hp hn
exact pathStartNonNilPA ${R} hp hn i`),
c('IsPath.getVert_eq_start_iff',null,`intro V G a b i p hp hi
exact pathStartPA ${R} hp i hi`),
c('IsPath.getVert_eq_end_iff',null,`intro V G a b i p hp hi
exact pathEndPA ${R} hp i hi`),
c('IsPath.nil_iff_eq',null,`intro V G a b p hp
exact pathNilIffPA ${R} hp`),
c('isPath_iff_nil',null,`intro V G a p
exact ⟨pathClosedNilPA ${R},fun h=>by cases h;exact nilPathCF⟩`),
c('isPath_iff_eq_nil',`∀ {V:Type u} {G:SimpleGraph V} {a:V} {p:G.Walk a a},p.IsPath↔p=Walk.nil`,`intro V G a p
exact ⟨fun h=>eqNilCF p (pathClosedNilPA ${R} h),fun e=>e.symm ▸ nilPathCF⟩`),
c('endpoint_notMem_support_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {a b x:V} [DecidableEq V] {p:G.Walk a b} (hp:p.IsPath) (h:x∈p.support),b≠x→b∉(takeUntilCF p x h).support`,`intro V G a b x inst p hp h hne
exact pathEndNotTakePA ${R} hp h hne`),
c('IsPath.injOn_support_of_isPath_map',null,`intro V W G H a b p f hp
exact pathMapSupportInjPA ${R} hp`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-path-index',sharedReceipt:'walk-find',host,cases,description:'Actual native finite path index uniqueness, start/end observation and nil characterization, first-hit exclusion and injectivity of graph-map values on finite support. PA finite support bounds and complete read maps, no quotient equality converse.'})
