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
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkClosure.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose Peanlib.WalkSubwalkClosure Peanlib.WalkSubwalkBase\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'



const cases=[
c('isSubwalk_rfl',null,`intro V G a b p
exact subwalkReflPA ${R} p`),
c('isSubwalk_nil_start',null,`intro V G a b p
exact subwalkNilStartPA ${R} p`),
c('nil_isSubwalk',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b),(Walk.nil:G.Walk a a).IsSubwalk p`,`intro V G a b p
exact subwalkNilStartPA ${R} p`),
c('isSubwalk_nil_end',null,`intro V G a b p
exact subwalkNilEndPA ${R} p`),
c('IsSubwalk.cons',null,`intros
apply subwalkConsPA ${R}
all_goals assumption`),
c('isSubwalk_cons',null,`intro V G a b d p h
exact subwalkConsPA ${R} (subwalkReflPA ${R} p) h`),
c('IsSubwalk.concat',null,`intros
apply subwalkConcatPA ${R}
all_goals assumption`),
c('isSubwalk_concat',null,`intro V G a b d p h
exact subwalkConcatPA ${R} (subwalkReflPA ${R} p) h`),
c('IsSubwalk.trans',null,`intros
apply subwalkTransPA ${R}
all_goals assumption`),
c('isSubwalk_nil_iff',null,`intro V G a b d p
exact subwalkToNilPA ${R} p`),
c('nil_isSubwalk_iff_exists',null,`intro V G x a b p
exact nilSubwalkAppendPA ${R} p`),
c('isSubwalk_of_append_left',null,`intros
apply subwalkOfAppendLeftPA ${R}
all_goals assumption`),
c('isSubwalk_of_append_right',null,`intros
apply subwalkOfAppendRightPA ${R}
all_goals assumption`),
c('IsSubwalk.map',null,`intros
apply subwalkMapPA ${R}
all_goals assumption`),
c('IsSubwalk.copy',null,`intros
apply subwalkCopyPA ${R}
all_goals assumption`),
c('IsSubwalk.dropLast',null,`intro V G a b d e p q h
exact subwalkTransPA ${R} (subwalkTakePA ${R} p (p.length-1)) h`),
c('IsSubwalk.tail',null,`intro V G a b d e p q h
exact subwalkTransPA ${R} (subwalkDropPA ${R} p 1) h`),
c('take_isSubwalk_take',null,`intro V G a b n k p h
exact subwalkNestedTakePA ${R} p n k h`),
c('drop_isSubwalk_drop',null,`intro V G a b n k p h
exact subwalkNestedDropPA ${R} p n k h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-subwalk-closure',sharedReceipt:'walk-index',host,cases,description:'Complete native finite subwalk existential relation closure under cons/concat/transitivity, maps/copy and nested take/drop. PA finite support infix equivalence via complete indexed reconstruction, arithmetic min/subtraction, finite nil/end witnesses. No arbitrary graph connectivity or quotient reflection.'})
