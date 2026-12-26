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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkEndsFinite.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose Peanlib.WalkEndsFinite Peanlib.WalkEndDarts Peanlib.WalkBasicFinite\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'



const cases=[
c('getVert_eq_getD_support',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat),p.getVert n=cleanWalkGetD p.support n b`,`intro V G a b p n
exact walkGetDPA ${R} p n`),
c('head_support',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b),p.support.head (walkSupportNonNilPA ${R} p)=a`,`intro V G a b p
exact walkHeadSupportPA ${R} p`),
c('getLast_support',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b),p.support.getLast (walkSupportNonNilPA ${R} p)=b`,`intro V G a b p
exact walkLastSupportPA ${R} p`),
c('head_darts_eq_firstDart',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.darts≠[]),p.darts.head h=firstDartCF ${R} p (dartsNonNilToWalkPA ${R} h)`,`intro V G a b p h
exact walkHeadDartPA ${R} p h`),
c('firstDart_eq_head_darts',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),firstDartCF ${R} p h=p.darts.head (walkToDartsNonNilPA ${R} h)`,`intro V G a b p h
exact (walkHeadDartPA ${R} p (walkToDartsNonNilPA ${R} h)).symm`),
c('getLast_darts_eq_lastDart',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.darts≠[]),p.darts.getLast h=lastDartCF ${R} p (dartsNonNilToWalkPA ${R} h)`,`intro V G a b p h
exact walkLastDartPA ${R} p h`),
c('lastDart_eq_getLast_darts',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),lastDartCF ${R} p h=p.darts.getLast (walkToDartsNonNilPA ${R} h)`,`intro V G a b p h
exact (walkLastDartPA ${R} p (walkToDartsNonNilPA ${R} h)).symm`),
c('head_edges_eq_mk_start_snd',null,`intro V G a b p h
exact walkHeadEdgePA ${R} p h`),
c('mk_start_snd_eq_head_edges',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),s(a,p.snd)=p.edges.head (walkToEdgesNonNilPA ${R} h)`,`intro V G a b p h
exact (walkHeadEdgePA ${R} p (walkToEdgesNonNilPA ${R} h)).symm`),
c('mk_start_snd_mem_edges',null,`intro V G a b p h
exact walkFirstEdgeMemPA ${R} p h`),
c('getLast_edges_eq_mk_penultimate_end',null,`intro V G a b p h
exact walkLastEdgePA ${R} p h`),
c('mk_penultimate_end_eq_getLast_edges',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil),s(p.penultimate,b)=p.edges.getLast (walkToEdgesNonNilPA ${R} h)`,`intro V G a b p h
exact (walkLastEdgePA ${R} p (walkToEdgesNonNilPA ${R} h)).symm`),
c('mk_penultimate_end_mem_edges',null,`intro V G a b p h
exact walkLastEdgeMemPA ${R} p h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-ends-finite',sharedReceipt:'walk-index',host,cases,description:'Actual native clamped getD walker and finite head/last vertex/dart/edge observations. PA complete support/edge bounds and predecessor arithmetic; native oriented edge values preserved exactly without quotient swaps.'})
