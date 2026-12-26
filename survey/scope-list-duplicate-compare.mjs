import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListDuplicate']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['duplicate_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.Mem.duplicate_cons_self','∀ {α:Type u} {l:List α} {x:α},x∈l→List.Duplicate x (x::l)','α l x h','exact duplicateConsMemPA shift unshift zero h'),
c('List.Duplicate.duplicate_cons','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x l→∀ y:α,List.Duplicate x (y::l)','α l x h y','exact duplicateConsPA shift unshift zero h y'),
c('List.Duplicate.mem','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x l→x∈l','α l x h','exact duplicateMemPA shift unshift zero h'),
c('List.Duplicate.mem_cons_self','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x (x::l)→x∈l','α l x h','exact duplicateMemConsSelfPA shift unshift zero h'),
c('List.duplicate_cons_self_iff','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x (x::l)↔x∈l','α l x','exact ⟨duplicateMemConsSelfPA shift unshift zero,duplicateConsMemPA shift unshift zero⟩'),
c('List.Duplicate.ne_nil','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x l→l≠[]','α l x h e','exact duplicateNilFalsePA shift zero x (e ▸ h)'),
c('List.not_duplicate_nil','∀ {α:Type u} (x:α),¬List.Duplicate x []','α x h','exact duplicateNilFalsePA shift zero x h'),
c('List.Duplicate.ne_singleton','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x l→∀ y:α,l≠[y]','α l x h y e','exact duplicateSingletonFalsePA shift unshift zero x y (e ▸ h)'),
c('List.not_duplicate_singleton','∀ {α:Type u} (x y:α),¬List.Duplicate x [y]','α x y h','exact duplicateSingletonFalsePA shift unshift zero x y h'),
c('List.Duplicate.elim_nil','∀ {α:Type u} {x:α},List.Duplicate x []→False','α x h','exact duplicateNilFalsePA shift zero x h'),
c('List.Duplicate.elim_singleton','∀ {α:Type u} {x y:α},List.Duplicate x [y]→False','α x y h','exact duplicateSingletonFalsePA shift unshift zero x y h'),
c('List.duplicate_cons_iff','∀ {α:Type u} {l:List α} {x y:α},List.Duplicate x (y::l)↔y=x∧x∈l∨List.Duplicate x l','α l x y','exact duplicateConsIffPA shift unshift zero l x y'),
c('List.Duplicate.of_duplicate_cons','∀ {α:Type u} {l:List α} {x y:α},List.Duplicate x (y::l)→x≠y→List.Duplicate x l','α l x y h hx','exact ((duplicateConsIffPA shift unshift zero l x y).mp h).elim (fun e=>False.elim (hx e.1.symm)) id'),
c('List.duplicate_cons_iff_of_ne','∀ {α:Type u} {l:List α} {x y:α},x≠y→(List.Duplicate x (y::l)↔List.Duplicate x l)','α l x y hx','exact ⟨fun h=>((duplicateConsIffPA shift unshift zero l x y).mp h).elim (fun e=>False.elim (hx e.1.symm)) id,fun h=>duplicateConsPA shift unshift zero h y⟩'),
c('List.Duplicate.mono_sublist','∀ {α:Type u} {l:List α} {x:α} {t:List α},List.Duplicate x l→l.Sublist t→List.Duplicate x t','α l x t h ht','exact duplicateMonoSublistPA shift unshift zero h ht'),
c('List.duplicate_iff_sublist','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x l↔[x,x].Sublist l','α l x','exact duplicateSublistIffPA shift unshift zero l x'),
c('List.nodup_iff_forall_not_duplicate','∀ {α:Type u} {l:List α},l.Nodup↔∀ x:α,¬List.Duplicate x l','α l','exact duplicateNodupIffPA shift unshift zero l'),
c('List.Duplicate.not_nodup','∀ {α:Type u} {l:List α} {x:α},List.Duplicate x l→¬l.Nodup','α l x h hn','exact (duplicateNodupIffPA shift unshift zero l).mp hn x h')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-duplicate',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native duplicate relation bidirectionally represented by two strictly ordered finite equal-element reads; PA successor/unshift, indexed embeddings and NoDup pairwise transport.'})
