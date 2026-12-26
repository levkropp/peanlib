import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkSupport\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('getVert_eq_support_getElem',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {n:Nat} (p:G.Walk a b) (h:n≤p.length),p.getVert n=p.support.get ⟨n,supportBoundPA ${R} p n h⟩`,`intro V G a b n p h
exact supportGetPA ${R} p n h`),
c('support_getElem_eq_getVert',null,`intro V G a b n p h
exact supportReverseGetPA ${R} p n h`),
c('support_getElem_length',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b),p.support.get ⟨p.length,supportBoundPA ${R} p p.length (Nat.le_refl _)⟩=b`,`intro V G a b p
exact (supportGetPA ${R} p p.length (Nat.le_refl _)).symm.trans (walkEndpointPA ${R} p p.length (Nat.le_refl _))`),
c('getVert_mem_support',null,`intro V G a b p i
exact getVertMemPA ${R} p i`),
c('getVert_cons',null,`intro V G a b z n p h hn
exact getVertConsPA ${R} p h n hn`),
c('adj_getVert_succ',null,`intro V G a b p i h
exact getVertAdjPA ${R} p i h`),
c("getVert_append'",null,`intro V G a b z p q i
exact leftAppendVertPA ${R} p q i`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-support',sharedReceipt:'walk-index',host,cases,description:'Actual finite vertex read in graph walk support, bounded adjacency and append boundary via checked PA minimum/subtraction and finite dependent traversal; no arbitrary graph connectivity.'})
