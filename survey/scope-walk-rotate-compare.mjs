import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const wc=p(read('survey/finite-data/walk-index/receipt/Replay.lean'))
const pc=p(read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean'))
const fc=p(read('survey/finite-data/walk-find/receipt/Replay.lean'))
const rc=p(read('survey/finite-data/list-rotate-compose/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc').replace('type_of% Replay.exportedNegative',fc)+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+'namespace Peanlib.ScopeListSum\nuniverse u\n'+read('survey/ScopeListRotate.lean.inc').split('theorem rotGoTake')[1].split('theorem rotAppendLen')[0].replace(/^/,'theorem rotGoTake')+'end Peanlib.ScopeListSum\n'+'def RotateCert := '+rc+'\n'+read('survey/ScopeWalkRotateFinite.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkRotateFinite\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('support_rotate',`∀ {V:Type u} {G:SimpleGraph V} {a:V} [DecidableEq V] (p:G.Walk a a) (x:V) (h:x∈p.support),(rotateCF p x h).support.tail.IsRotated p.support.tail`,`intro V G a inst p x h
exact supportRotatePA ${R} p x h`),
c('mem_support_rotate_iff',`∀ {V:Type u} {G:SimpleGraph V} {a y:V} [DecidableEq V] (p:G.Walk a a) (x:V) (h:x∈p.support),y∈(rotateCF p x h).support↔y∈p.support`,`intro V G a y inst p x h
exact memRotatePA ${R} p x y h`),
c('rotate_darts',`∀ {V:Type u} {G:SimpleGraph V} {a:V} [DecidableEq V] (p:G.Walk a a) (x:V) (h:x∈p.support),(rotateCF p x h).darts.IsRotated p.darts`,`intro V G a inst p x h
exact dartsRotatePA ${R} p x h`),
c('rotate_edges',`∀ {V:Type u} {G:SimpleGraph V} {a:V} [DecidableEq V] (p:G.Walk a a) (x:V) (h:x∈p.support),(rotateCF p x h).edges.IsRotated p.edges`,`intro V G a inst p x h
exact edgesRotatePA ${R} p x h`),
c('length_rotate',`∀ {V:Type u} {G:SimpleGraph V} {a:V} [DecidableEq V] (p:G.Walk a a) (x:V) (h:x∈p.support),(rotateCF p x h).length=p.length`,`intro V G a inst p x h
exact lengthRotatePA ${R} p x h`),
c('nil_rotate',`∀ {V:Type u} {G:SimpleGraph V} {a x:V} [DecidableEq V] {p:G.Walk a a} (h:x∈p.support),(rotateCF p x h).Nil↔p.Nil`,`intro V G a x inst p h
exact nilRotatePA ${R} p x h`),
c('rotate_eq_nil',`∀ {V:Type u} {G:SimpleGraph V} {a x:V} [DecidableEq V] {p:G.Walk a a} (h:x∈p.support),rotateCF p x h=Walk.nil↔p=Walk.nil`,`intro V G a x inst p h
constructor
· intro eq
  have hn:(rotateCF p x h).Nil:=eq.symm ▸ Walk.Nil.nil
  exact eqNilCF p ((nilRotatePA ${R} p x h).mp hn)
· intro eq
  have hn:p.Nil:=eq.symm ▸ Walk.Nil.nil
  exact eqNilCF _ ((nilRotatePA ${R} p x h).mpr hn)`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_rotate_9c725b63fdc5f3ff',cohort:'walk-rotate',host,cases,description:'Actual native finite closed walk rotation at first-hit vertex. PA modulo selection and checked finite split/concatenation give full native cyclic support/dart/edge list witnesses, length and membership invariance, no quotient swaps.'})
