import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['basic_final_'+source.replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.mem_permutations_of_perm_lemma','∀ {α:Type u} {is l:List α},(l.Perm ([]++is)→(∃ (t0:List α) (_:t0.Perm []), l=t0++is) ∨ l∈Peanlib.ListPermRecClean.permAuxCF is [])→l.Perm is→l∈Peanlib.ListPermRecClean.permCF is','α is l h p','apply permMemberFromAuxCF shift unshift zero is l _ p\nintro hp;cases h hp with\n| inl h=>obtain ⟨t,ht,e⟩:=h;exact Or.inl ⟨t,ht,e⟩\n| inr h=>exact Or.inr h'),
c('List.mem_permutationsAux_of_perm','∀ {α:Type u} {ts is l:List α},l.Perm (is++ts)→(∃ (i0:List α) (_:i0.Perm is), l=i0++ts) ∨ l∈Peanlib.ListPermRecClean.permAuxCF ts is','α ts is l p','cases permAuxCompletePA shift unshift zero outside ts is l p with\n| inl h=>obtain ⟨t,ht,e⟩:=h;exact Or.inl ⟨t,ht,e⟩\n| inr h=>exact Or.inr h'),
c('List.mem_permutations','∀ {α:Type u} {s t:List α},s∈Peanlib.ListPermRecClean.permCF t↔s.Perm t','α s t','exact permMemIffPA shift unshift zero outside s t'),
c('List.perm_pair','∀ {α:Type u} {a b:α} {l:List α},l.Perm [a,b]↔l=[a,b] ∨ l=[b,a]','α a b l','exact permPairPA shift unshift zero outside a b l'),
c('List.pair_perm','∀ {α:Type u} {a b:α} {l:List α},([a,b]:List α).Perm l↔l=[a,b] ∨ l=[b,a]','α a b l','exact Iff.trans ⟨List.Perm.symm,List.Perm.symm⟩ (permPairPA shift unshift zero outside a b l)')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-permutation-complete',sharedReceipt:'list-sort-insert-core',host,cases,description:'Completeness of native efficient permutation enumeration using PA-indexed membership, proof-relevant occurrence cancellation and list-pair classification.'})
