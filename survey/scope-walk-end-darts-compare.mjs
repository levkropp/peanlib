import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkSupport Peanlib.WalkNilIndex Peanlib.WalkEndDarts\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('adj_penultimate',null,`intro V G a b p h
exact adjPenultimatePA ${R} p h`),
c('support_getElem_length_sub_one_eq_penultimate',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b},p.support.get ⟨p.length-1,supportBoundPA ${R} p (p.length-1) (subOneBoundCF p.length)⟩=p.penultimate`,`intro V G a b p
exact (supportGetPA ${R} p (p.length-1) (subOneBoundCF p.length)).symm`),
c('support_getElem_one',null,`intro V G a b p h
exact supportReverseGetPA ${R} p 1 h`),
c('snd_eq_support_getElem_one',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),p.snd=p.support.get ⟨1,supportBoundPA ${R} p 1 (positiveLenCF p h)⟩`,`intro V G a b p h
exact supportGetPA ${R} p 1 (positiveLenCF p h)`),
c('firstDart_eq',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) (h0:0<p.darts.length),firstDartCF ${R} p h=p.darts.get ⟨0,h0⟩`,`intro V G a b p h h0
exact firstDartReadPA ${R} p h h0`),
c('lastDart_eq',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) (h0:0<p.darts.length),lastDartCF ${R} p h=p.darts.get ⟨p.darts.length-1,predLtPA ${R} p.darts.length h0⟩`,`intro V G a b p h h0
exact lastDartReadPA ${R} p h h0`),
c('firstDart_mem_darts',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),firstDartCF ${R} p h∈p.darts`,`intro V G a b p h
exact firstDartMemPA ${R} p h`),
c('lastDart_mem_darts',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),lastDartCF ${R} p h∈p.darts`,`intro V G a b p h
exact lastDartMemPA ${R} p h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-end-darts',sharedReceipt:'walk-index',host,cases,description:'Actual finite initial/final dart and penultimate vertex reads and membership, PA truncated subtraction predecessor and finite adjacency bound.'})
