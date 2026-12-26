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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFurther.lean.inc')+'\nuniverse u v\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkMapFurther Peanlib.WalkMapFinite\n\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'



const cases=[
c('map_copy',null,`intro V W G H f a b d e p ha hb
exact mapCopyPA ${R} f p ha hb`),
c('map_eq_of_eq',null,`intro V W G H a b p f g e
exact mapEqOfEqPA ${R} p g e`),
c('map_eq_nil_iff',`∀ {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a:V} {p:G.Walk a a},p.map f=Walk.nil↔p=Walk.nil`,`intro V W G H f a p
exact mapEqNilPA ${R} f`),
c('length_mapLe',null,`intro V G H h a b p
exact walkMapLenPA ${R} (Hom.ofLE h) p`),
c('support_mapLe_eq_support',null,`intro V G H h a b p
exact mapLeSupportPA ${R} h p`),
c('edges_mapLe_eq_edges',null,`intro V G H h a b p
exact mapLeEdgesPA ${R} h p`),
c('edgeSet_mapLe_eq_edgeSet',null,`intro V G H h a b p
exact mapLeEdgeSetPA ${R} h p`),
c('reverse_mapLe',null,`intro V G H h a b p
exact walkMapReversePA ${R} (Hom.ofLE h) p`),
c('mapLe_append',null,`intro V G H h a b d p q
exact walkMapAppendPA ${R} (Hom.ofLE h) p q`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-map-further',sharedReceipt:'walk-index',host,cases,description:'Actual native finite graph inclusion maps preserve complete support and edge values via PA length/read bounds; edge set equality is direct congruence of identical finite edge lists, not arbitrary set extensionality. Finite dependent map copy, nil, reverse/append also verified.'})
