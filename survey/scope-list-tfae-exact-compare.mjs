import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListTFAEExact']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.TFAE\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['tfae_exact_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),(intro?'\n  intro '+intro+'\n':'\n')+pr+'  '+proof.replaceAll('\n','\n  ')]



const cases=[
c('List.tfae_nil','List.TFAE []','','exact tfaeNilPA shift zero'),
c('List.tfae_singleton','∀ p:Prop,List.TFAE [p]','p','exact tfaeSinglePA shift unshift zero p'),
c('List.tfae_cons_of_mem','∀ {a b:Prop} {l:List Prop},b∈l→(List.TFAE (a::l)↔(a↔b)∧List.TFAE l)','a b l h','exact tfaeConsMemPA shift unshift zero h'),
c('List.tfae_cons_cons','∀ {a b:Prop} {l:List Prop},List.TFAE (a::b::l)↔(a↔b)∧List.TFAE (b::l)','a b l','exact tfaeConsMemPA shift unshift zero (List.Mem.head l)'),
c('List.tfae_cons_self','∀ {a:Prop} {l:List Prop},List.TFAE (a::a::l)↔List.TFAE (a::l)','a l','exact (tfaeConsMemPA shift unshift zero (List.Mem.head l)).trans ⟨And.right,fun h=>⟨Iff.rfl,h⟩⟩'),
c('List.tfae_of_forall','∀ (b:Prop) (l:List Prop),(∀ a∈l,a↔b)→List.TFAE l','b l h','exact tfaeOfForallPA shift unshift zero b l h'),
c('List.tfae_of_cycle','∀ {a b:Prop} {l:List Prop},List.IsChain (fun p q:Prop=>p→q) (a::b::l)→(l.getLastD b→a)→List.TFAE (a::b::l)','a b l hc hl','exact tfaeCyclePA shift unshift zero a b l hc hl'),
c('List.TFAE.out','∀ {l:List Prop},List.TFAE l→∀ n₁ n₂:Nat,{a b:Prop}→l.rotGetOpt n₁=some a→l.rotGetOpt n₂=some b→(a↔b)','l h n₁ n₂ a b h₁ h₂','exact tfaeOutPA shift unshift zero h n₁ n₂ h₁ h₂'),
c('List.forall_tfae','∀ {α:Type u} (l:List (α→Prop)),(∀ a:α,(l.map (fun p=>p a)).TFAE)→(l.map (fun p=>∀ a,p a)).TFAE','α l h','exact tfaeForallPA shift unshift zero l h'),
c('List.exists_tfae','∀ {α:Type u} (l:List (α→Prop)),(∀ a:α,(l.map (fun p=>p a)).TFAE)→(l.map (fun p=>∃ a,p a)).TFAE','α l h','exact tfaeExistsPA shift unshift zero l h'),
c('List.TFAE.not','∀ {l:List Prop},l.TFAE→(l.map Not).TFAE','l h','exact tfaeNotPA shift unshift zero h')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-tfae-exact',sharedReceipt:'list-sort-insert-core',host,cases,description:'Constructive finite proposition list equivalence, PA bounded member/read index transport, chain cycle paths, predicate map and quantifier monotonicity. Classical converse of negation equivalence intentionally excluded.'})
