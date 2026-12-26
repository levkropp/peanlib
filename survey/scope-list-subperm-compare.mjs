import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['subperm_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('List.subperm_iff','∀ {α:Type u} {l r:List α},l.Subperm r↔∃ s,s.Perm r ∧ l.Sublist s','α l r','exact subpermSwapPA shift unshift zero l r'),
c('List.subperm_singleton_iff','∀ {α:Type u} {l:List α} {a:α},l.Subperm [a]↔l=[] ∨ l=[a]','α l a','exact subpermSingletonPA shift unshift zero leShift a l'),
c('List.subperm_cons_self','∀ {α:Type u} {l:List α} {a:α},l.Subperm (a::l)','α l a','exact ⟨l,List.Perm.refl l,basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingSkipPA shift l l a (basicSubToEmbedPA shift unshift zero (List.Sublist.refl l)))⟩'),
c('List.subperm.of_cons','∀ {α:Type u} (a:α) {l r:List α},(a::l).Subperm (a::r)→l.Subperm r','α a l r h','exact subpermConsInvPA shift unshift zero outside a h'),
c('List.subperm.cons','∀ {α:Type u} (a:α) {l r:List α},l.Subperm r→(a::l).Subperm (a::r)','α a l r h','exact subpermConsPA shift unshift zero a h'),
c('List.Subperm.append','∀ {α:Type u} {l r t w:List α},l.Subperm r→t.Subperm w→(l++t).Subperm (r++w)','α l r t w h g','exact subpermAppendPA shift unshift zero h g'),
c('List.map_subperm_map_iff','∀ {α:Type u} {β:Type v} {l r:List α} {f:α→β},Function.Injective f→((l.map f).Subperm (r.map f)↔l.Subperm r)','α β l r f hf','exact subpermMapIffPA shift unshift zero f hf l r'),
c('List.Subperm.map','∀ {α:Type u} {β:Type v} {l r:List α} {f:α→β},Function.Injective f→l.Subperm r→(l.map f).Subperm (r.map f)','α β l r f hf h','exact (subpermMapIffPA shift unshift zero f hf l r).mpr h'),
c('List.Nodup.subperm','∀ {α:Type u} {l r:List α},l.Nodup→l⊆r→l.Subperm r','α l r h g','exact subpermNodupPA shift unshift zero outside l r h g')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-subperm',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native subpermutation equivalence with unselected finite remainder, occurrence cancellation, append, injective map, and nodup selection using PA indexed embeddings.'})
