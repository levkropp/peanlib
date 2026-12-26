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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+read('survey/ScopeWalkPathFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathDecompose.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkPathFinite Peanlib.WalkPathDecompose\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'

const cases=[
c('IsPath.drop_of_drop',null,`intro V G a b n k p h hle
exact pathNestedDropPA ${R} h hle`),
c('IsPath.mem_support_iff_exists_append',null,`intro V G a b d p hp
exact pathMemAppendPA ${R} hp`),
c('IsPath.disjoint_support_of_append',null,`intro V G a b d p q h hq
exact pathAppendTailDisjointPA ${R} h hq`),
c('IsPath.ne_of_mem_support_of_append',null,`intro V G a b d p q h x y hy hx hy'
exact pathAppendNePA ${R} h hy hx hy'`),
c('IsPath.tail',null,`intro V G a b p hp
exact pathDropPA (walkC ${R}) hp 1`),
c('IsPath.dropLast',null,`intro V G a b p hp
exact pathTakePA (walkC ${R}) hp (p.length-1)`),
c('IsTrail.takeUntil',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} {p:G.Walk a b} (hp:p.IsTrail) (h:x∈p.support),(takeUntilCF p x h).IsTrail`,`intro V G inst x a b p hp h
exact (trailFindSplitPA ${R} hp h).1`),
c('IsTrail.dropUntil',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} {p:G.Walk a b} (hp:p.IsTrail) (h:x∈p.support),(dropUntilCF p x h).IsTrail`,`intro V G inst x a b p hp h
exact (trailFindSplitPA ${R} hp h).2.1`),
c('IsPath.takeUntil',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} {p:G.Walk a b} (hp:p.IsPath) (h:x∈p.support),(takeUntilCF p x h).IsPath`,`intro V G inst x a b p hp h
exact pathFindLeftPA ${R} hp h`),
c('IsPath.dropUntil',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} {p:G.Walk a b} (hp:p.IsPath) (h:x∈p.support),(dropUntilCF p x h).IsPath`,`intro V G inst x a b p hp h
exact pathFindRightPA ${R} hp h`),
c('IsTrail.disjoint_edges_takeUntil_dropUntil',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} [DecidableEq V] {x:V} {p:G.Walk a b} (hp:p.IsTrail) (h:x∈p.support),(takeUntilCF p x h).edges.Disjoint (dropUntilCF p x h).edges`,`intro V G a b inst x p hp h
exact (trailFindSplitPA ${R} hp h).2.2`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-path-decompose',sharedReceipt:'walk-find',host,cases,description:'Actual native finite path/trail nested drop, endpoint disjointness, complete finite membership append witnesses and first-hit split closure. PA min/subtraction, bounded first-hit and native exact list observations; no unsupported quotient equality.'})
