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
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('getVert_support_idxOf',null,`intro V G a b x inst p h
exact getVertIdxPA ${R} p x h`),
c('takeUntil_eq_take',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),takeUntilCF p x h=(p.take (idxCF x p.support)).copy rfl (getVertIdxPA ${R} p x h)`,`intro V G b x a inst p h
exact takeUntilEqPA ${R} p x h`),
c('dropUntil_eq_drop',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),dropUntilCF p x h=(p.drop (idxCF x p.support)).copy (getVertIdxPA ${R} p x h) rfl`,`intro V G b x a inst p h
exact dropUntilEqPA ${R} p x h`),
c('length_takeUntil',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),(takeUntilCF p x h).length=idxCF x p.support`,`intro V G b x a inst p h
exact takeUntilLenPA ${R} p x h`),
c('length_dropUntil',`∀ {V:Type u} {G:SimpleGraph V} {b x a:V} [DecidableEq V] (p:G.Walk a b) (h:x∈p.support),(dropUntilCF p x h).length=p.length-idxCF x p.support`,`intro V G b x a inst p h
exact dropUntilLenPA ${R} p x h`),
c('take_spec',`∀ {V:Type u} {G:SimpleGraph V} [DecidableEq V] {x a b:V} (p:G.Walk a b) (h:x∈p.support),(takeUntilCF p x h).append (dropUntilCF p x h)=p`,`intro V G inst x a b p h
exact takeUntilSplitPA ${R} p x h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_find_7d1e29357160d485',cohort:'walk-find',host,cases,description:'Actual first-vertex native finite walk split: certified PA index membership shift and bound from list marker plus min/subtraction graph and full dependent finite walk reconstruction. Clean takeUntil/dropUntil proof-field normalization exact original.'})
