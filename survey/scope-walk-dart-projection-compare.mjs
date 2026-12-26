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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkDartInfix.lean.inc')+'\n'+read('survey/ScopeWalkDartProjection.lean.inc')+'\nuniverse u v\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkDartProjection Peanlib.WalkMapFinite Peanlib.WalkSupport\n\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'




const cases=[
c('map_fst_darts',null,`intro V G a b p
exact mapFstDartsPA ${R} p`),
c('map_snd_darts',null,`intro V G a b p
exact mapSndDartsPA ${R} p`),
c('cons_map_snd_darts',null,`intro V G a b p
exact consMapSndDartsPA ${R} p`),
c('map_fst_darts_append',null,`intro V G a b p
exact mapFstAppendPA ${R} p`),
c('fst_darts_getElem',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {i:Nat} (h:i<p.darts.length),(p.darts.get ⟨i,h⟩).fst=p.support.dropLast.get ⟨i,fstDartBoundPA ${R} p i h⟩`,`intro V G a b p i h
exact fstDartReadPA ${R} p i h`),
c('snd_darts_getElem',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} {i:Nat} (h:i<p.darts.length),(p.darts.get ⟨i,h⟩).snd=p.support.tail.get ⟨i,sndDartBoundPA ${R} p i h⟩`,`intro V G a b p i h
exact sndDartReadPA ${R} p i h`),
c('support_getElem_zero',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b),p.support.get ⟨0,supportBoundPA ${R} p 0 (Nat.zero_le _)⟩=a`,`intro V G a b p
exact (supportGetPA ${R} p 0 (Nat.zero_le _)).symm.trans p.getVert_zero`),
c('mem_darts_iff_infix_support',null,`intros
apply dartMemInfixPA ${R}`),
c('mem_darts_iff_fst_snd_infix_support',null,`intro V G a b p d
exact dartMemInfixPairPA ${R} p d`),
c('dart_fst_mem_support_of_mem_darts',null,`intro V G a b p d h
exact dartMemSupportFstPA ${R} p h`),
c('dart_snd_mem_support_of_mem_darts',null,`intro V G a b p d h
exact dartMemSupportSndPA ${R} p h`),
c('darts_nodup_of_support_nodup',null,`intro V G a b p h
exact dartsNodupPA ${R} h`),
c('edges_eq_zipWith_support',null,`intro V G a b p
exact edgesZipPA ${R} p`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-dart-projection',sharedReceipt:'walk-index',host,cases,description:'Actual native finite dart endpoint projections and complete map/zip equality through PA bounded support/Dart/edge index graph and min/length arithmetic; oriented dart nodup from support index uniqueness and exact infix equivalence.'})
