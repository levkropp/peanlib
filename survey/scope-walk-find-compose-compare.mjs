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
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+read('survey/ScopeWalkFindComposition.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkFindComposition\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'

const cases=[
c('takeUntil_append_of_mem_left',`∀ {V:Type u} {G:SimpleGraph V} {b d a:V} [inst:DecidableEq V] {x:V} (p:G.Walk a b) (q:G.Walk b d) (h:x∈p.support),takeUntilCF (p.append q) x (memAppendLeftCF ${R} p q h)=takeUntilCF p x h`,`intro V G b d a inst x p q h
exact takeAppendPA ${R} p q h`),
c('snd_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V], x≠a → ∀ (p:G.Walk a b) (h:x∈p.support),(takeUntilCF p x h).snd=p.snd`,`intro V G b x a inst hne p h
exact sndTakePA ${R} p h hne`),
c('takeUntil_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {b a:V} [DecidableEq V] {w x:V} (p:G.Walk a b) (h:w∈p.support) (hx:x∈(takeUntilCF p w h).support),takeUntilCF (takeUntilCF p w h) x hx=takeUntilCF p x (memTakeSubsetCF ${R} p h hx)`,`intro V G b a inst w x p h hx
exact takeTakePA ${R} p h hx`),
c('notMem_support_takeUntil_support_takeUntil_subset',`∀ {V:Type u} {G:SimpleGraph V} {b w a:V} [DecidableEq V] {p:G.Walk a b} {x:V},x≠w → ∀ (h:w∈p.support) (hx:x∈(takeUntilCF p w h).support),w∉(takeUntilCF p x (memTakeSubsetCF ${R} p h hx)).support`,`intro V G b w a inst p x hne h hx
exact takeBeforeHitPA ${R} p hne h hx`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-find-compose',sharedReceipt:'walk-find',host,cases,description:'Full native finite first-hit prefix composition, append preservation, next vertex, and strict earlier first-hit exclusion. Constructive finite matching, PA first-hit index bounds, prefix read and length ordering.'})
