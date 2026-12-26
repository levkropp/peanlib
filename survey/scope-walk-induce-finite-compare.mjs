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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFurther.lean.inc')+'\n'+read('survey/ScopeWalkInduceFinite.lean.inc')+'\nuniverse u v\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkMapFurther Peanlib.WalkMapFinite Peanlib.WalkInduceFinite\n\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'




const cases=[
c('support_induce',`∀ {V:Type u} {G:SimpleGraph V} {s:Set V} {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s),(induceCF ${R} s p hw).support=p.support.attachWith (Membership.mem s) hw`,`intro V G s a b p hw
exact induceSupportPA ${R} s p hw`),
c('map_induce',`∀ {V:Type u} {G:SimpleGraph V} {s:Set V} {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s),(induceCF ${R} s p hw).map (induceInclusionCF G s)=p`,`intro V G s a b p hw
exact mapInducePA ${R} s p hw`),
c('map_induce_induceHomOfLE',`∀ {V:Type u} {G:SimpleGraph V} {s t:Set V} (h:s⊆t) {a b:V} (p:G.Walk a b) (hw:∀ x∈p.support,x∈s),(induceCF ${R} s p hw).map (induceSubsetCF G h)=induceCF ${R} t p (fun x hx=>h (hw x hx))`,`intro V G s t h a b p hw
exact mapInduceSubsetPA ${R} h p hw`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-induce-finite',sharedReceipt:'walk-index',host,cases,description:'Actual native induced finite-subtype walk and inclusion roundtrip, preserving complete finite support and dependent vertex membership proofs. PA finite length and index graph, clean native graph/recursor and subtype hom data kernel normalization; only supplied membership evidence on finite sequence is used.'})
