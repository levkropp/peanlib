import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkDartIndex\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('darts_getElem_eq_getVert',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (n:Nat) (h:n<p.darts.length),p.darts.get ⟨n,h⟩=⟨(p.getVert n,p.getVert (n+1)),getVertAdjPA ${R} p n (dartsBoundPA ${R} p n h)⟩`,`intro V G a b p n h
exact dartGetPA ${R} p n h`),
c('getElem_edges',null,`intro V G a b p n h
exact edgeGetPA ${R} p n h`),
c('getElem_edges_eq_edge_getElem_darts',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {i:Nat} (h:i<p.edges.length),p.edges.get ⟨i,h⟩=(p.darts.get ⟨i,(Peanlib.WalkLength.walkDartsLengthPA (arithC ${R}) p).symm ▸ edgesBoundPA ${R} p i h⟩).edge`,`intro V G a b p i h
exact edgeDartReadPA ${R} p i h _`),
c('edge_getElem_darts',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {i:Nat} (h:i<p.darts.length),(p.darts.get ⟨i,h⟩).edge=p.edges.get ⟨i,(Peanlib.WalkLength.walkEdgesLengthPA (arithC ${R}) p).symm ▸ dartsBoundPA ${R} p i h⟩`,`intro V G a b p i h
exact (edgeDartReadPA ${R} p i _ h).symm`),
c('mk_mem_edges_iff_exists',null,`intro V G a b x y p
exact memEdgeIndexPA ${R} p`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-dart-index',sharedReceipt:'walk-index',host,cases,description:'Finite walk dart/edge read and membership iff actual bounded consecutive vertices, checked PA traversal lengths and adjacency witness; quotient edge constructors only, no quotient extensional inference.'})
