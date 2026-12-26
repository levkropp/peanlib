import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicIndex']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['permbasic_idx_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.Perm.subset_congr_left','∀ {α:Type u} {l r t:List α},l.Perm r→(l⊆t↔r⊆t)','α l r t p','exact permSubsetLeftPA shift unshift zero l r t p'),
c('List.Perm.subset_congr_right','∀ {α:Type u} {l r t:List α},l.Perm r→(t⊆l↔t⊆r)','α l r t p','exact permSubsetRightPA shift unshift zero l r t p'),
c('List.set_perm_cons_eraseIdx','∀ {α:Type u} {l:List α} {n:Nat},n<l.length→∀ a:α,(l.set n a).Perm (a::l.eraseIdx n)','α l n h a','exact permSetErasePA unshift l n h a'),
c('List.getElem_cons_eraseIdx_perm','∀ {α:Type u} {l:List α} {n:Nat} (h:n<l.length),(l.get ⟨n,h⟩::l.eraseIdx n).Perm l','α l n h','exact permReadErasePA unshift l n h'),
c('List.perm_insertIdx_iff_of_le','∀ {α:Type u} {l r:List α} {m n:Nat},m≤l.length→n≤r.length→∀ a:α,(l.insertIdx m a).Perm (r.insertIdx n a)↔l.Perm r','α l r m n hm hn a','exact permInsertIffBoundPA shift unshift zero outside leUnshift l r m n hm hn a'),
c('List.Perm.insertIdx_of_le','∀ {α:Type u} {l r:List α} {m n:Nat},m≤l.length→n≤r.length→∀ a:α,l.Perm r→(l.insertIdx m a).Perm (r.insertIdx n a)','α l r m n hm hn a p','exact (permInsertIffBoundPA shift unshift zero outside leUnshift l r m n hm hn a).mpr p'),
c('List.perm_insertIdx_iff','∀ {α:Type u} {l r:List α} {n:Nat} {a:α},(l.insertIdx n a).Perm (r.insertIdx n a)↔l.Perm r','α l r n a','exact permInsertIffPA shift unshift zero outside leUnshift l r n a'),
c('List.Perm.insertIdx','∀ {α:Type u} {l r:List α},l.Perm r→∀ (n:Nat) (a:α),(l.insertIdx n a).Perm (r.insertIdx n a)','α l r p n a','exact (permInsertIffPA shift unshift zero outside leUnshift l r n a).mpr p'),
c('List.perm_eraseIdx_of_getElem?_eq','∀ {α:Type u} {l r:List α} {m n:Nat},l.rotGetOpt m=r.rotGetOpt n→((l.eraseIdx m).Perm (r.eraseIdx n)↔l.Perm r)','α l r m n e','exact permEraseOptIffPA shift unshift zero outside leUnshift l r m n e'),
c('List.Perm.eraseIdx_of_getElem?_eq','∀ {α:Type u} {l r:List α} {m n:Nat},l.rotGetOpt m=r.rotGetOpt n→l.Perm r→(l.eraseIdx m).Perm (r.eraseIdx n)','α l r m n e p','exact (permEraseOptIffPA shift unshift zero outside leUnshift l r m n e).mpr p'),
c('List.perm_option_toList','∀ {α:Type u} {l r:Option α},l.toList.Perm r.toList↔l=r','α l r','exact permOptionIffPA shift unshift zero l r')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-perm-basic-index',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native permutation transport through indexed insertion/set/erase, selected optional read equality, finite subset and option cardinality; checked PA bound descent and cancellation.'})
