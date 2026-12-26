import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host='import Mathlib.Combinatorics.SimpleGraph.Walk.Operations\nimport Replay\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkSupportRelations\n'
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('tail_support_append',null,`intro V G a b z p q
exact tailSupportAppendPA ${R} p q`),
c('mem_tail_support_append_iff',null,`intro V G x a b z p q
exact memTailSupportAppendPA ${R} p q x`),
c('mem_support_append_iff',null,`intro V G x a b z p q
exact memSupportAppendPA ${R} p q x`),
c('support_prefix_support_append',null,`intro V G a b z p q
exact ⟨q.support.tail,(supportAppendPA ${R} p q).symm⟩`),
c('support_suffix_support_append',null,`intro V G a b z p q
exact ⟨p.support.dropLast,(supportAppendDropLastPA ${R} p q).symm⟩`),
c('support_subset_support_append_left',null,`intro V G a b z p q x hx
exact (memSupportAppendPA ${R} p q x).mpr (Or.inl hx)`),
c('support_subset_support_append_right',null,`intro V G a b z p q x hx
exact (memSupportAppendPA ${R} p q x).mpr (Or.inr hx)`),
c('support_prefix_support_concat',null,`intro V G a b z p h
exact ⟨[z],(supportAppendPA ${R} p (Walk.cons h Walk.nil)).symm⟩`),
c('support_subset_support_concat',null,`intro V G a b z p h x hx
exact (memSupportAppendPA ${R} p (Walk.cons h Walk.nil) x).mpr (Or.inl hx)`),
c('support_dropLast',null,`intro V G a b p h
exact supportDropLastPA ${R} p h`),
c('support_dropLast_concat',null,`intro V G a b p h
rw [supportDropLastPA ${R} p h]
exact supportDropLastConcatPA ${R} p`),
c('support_tail_of_not_nil',null,`intro V G a b p h
exact supportTailPA ${R} p h`),
c('cons_support_tail',null,`intro V G a b p h
rw [supportTailPA ${R} p h]
exact (supportHeadTailCF p).symm`),
c('darts_dropLast',null,`intro V G a b p
exact dartsDropLastPA ${R} p`),
c('edges_dropLast',null,`intro V G a b p
exact edgesDropLastPA ${R} p`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-support-relations',sharedReceipt:'walk-index',host,cases,description:'Full finite walk prefix/suffix/support membership and tail/drop-last equations via complete PA-checked native support list reconstruction and bounded arithmetic.'})
