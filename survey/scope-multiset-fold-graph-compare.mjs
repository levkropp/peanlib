import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicReverse','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFold','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermutationMap','ScopeListPermutationPrime','ScopeListPermutationEquivalent','ScopeListPermBasicRel','ScopeListPermBasicOperations','ScopeListFoldDuality','ScopeMultisetFoldGraph']
let host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Fold\nimport Mathlib.Data.Multiset.MapFold\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have strict : SortStrict := by\n    intro n m h ne bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(7)+'    intro law _\n    exact law n m h ne bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['multiset_fold_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
host += '\nnamespace Peanlib.ScopeListSum\n'
for(const [n,tp] of [['shift','VecShift'],['unshift','VecUnshift'],['zero','VecZero'],['strict','SortStrict'],['comp','VecComplement']]) {
  host += 'theorem multi_'+n+' : '+tp+' := by\n'+pr+'  exact '+n+'\n'
}
host += 'end Peanlib.ScopeListSum\n'
const R='multiFoldrCF multi_shift multi_unshift multi_zero multi_strict'
const L='multiFoldlCF multi_shift multi_unshift multi_zero'
const cases=[
c('Multiset.foldr_swap',`∀ {α:Type v} {β:Type u} (f:α→β→β) [hc:LeftCommutative f] (b:β) (s:Multiset α),${R} f (fun x y b=>hc.left_comm x y b) b s=${L} (fun x y=>f y x) (fun b x y=>hc.left_comm y x b) b s`,'α β f hc b s','exact multiFoldrSwapPA shift unshift zero strict comp f (fun x y b=>hc.left_comm x y b) b s'),
c('Multiset.foldl_swap',`∀ {α:Type v} {β:Type u} (f:β→α→β) [hc:RightCommutative f] (b:β) (s:Multiset α),${L} f (fun b x y=>hc.right_comm b x y) b s=${R} (fun x y=>f y x) (fun x y b=>hc.right_comm b y x) b s`,'α β f hc b s','exact multiFoldlSwapPA shift unshift zero strict f (fun b x y=>hc.right_comm b x y) b s'),
c('Multiset.coe_foldr_swap',`∀ {α:Type v} {β:Type u} (f:α→β→β) [hc:LeftCommutative f] (b:β) (l:List α),${R} f (fun x y b=>hc.left_comm x y b) b (l:Multiset α)=l.foldl (fun x y=>f y x) b`,'α β f hc b l','exact (foldDualFlipLeftPA shift unshift zero strict comp f (fun x y b=>hc.left_comm x y b) l b).symm')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'multiset-fold-graph',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual arbitrary Multiset quotient scalar accumulator folds: clean native quotient lifts using PA-certified permutation/fold index invariance, actual source normalized by kernel proof irrelevance, full binary accumulator reverse direction.'})
