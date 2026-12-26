import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermutationMap','ScopeListPermutationPrime','ScopeListPermutationEquivalent']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['basic_final_'+source.replaceAll("'",'Prime').replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c("List.perm_permutations'Aux_comm","∀ {α:Type u} (a b:α) (l:List α),((List.permutations'Aux a l).flatMap (List.permutations'Aux b)).Perm ((List.permutations'Aux b l).flatMap (List.permutations'Aux a))",'α a b l','exact permPrimeDoublePA shift unshift zero a b l'),
c("List.Perm.permutations'","∀ {α:Type u} {s t:List α},s.Perm t→s.permutations'.Perm t.permutations'",'α s t p','exact permPrimeTransportPA shift unshift zero p'),
c("List.permutations_perm_permutations'","∀ {α:Type u} (ts:List α),(Peanlib.ListPermRecClean.permCF ts).Perm ts.permutations'",'α ts','exact permEquivalentPA shift unshift zero ts'),
c("List.mem_permutations'","∀ {α:Type u} {s t:List α},s∈t.permutations'↔s.Perm t",'α s t','exact permPrimeMemIffPA shift unshift zero outside s t'),
c('List.Perm.permutations','∀ {α:Type u} {s t:List α},s.Perm t→(Peanlib.ListPermRecClean.permCF s).Perm (Peanlib.ListPermRecClean.permCF t)','α s t p','exact permEffTransportPA shift unshift zero p'),
c('List.perm_permutations_iff','∀ {α:Type u} {s t:List α},(Peanlib.ListPermRecClean.permCF s).Perm (Peanlib.ListPermRecClean.permCF t)↔s.Perm t','α s t','exact permEffTransportIffPA shift unshift zero outside s t'),
c("List.perm_permutations'_iff","∀ {α:Type u} {s t:List α},s.permutations'.Perm t.permutations'↔s.Perm t",'α s t','exact permPrimeTransportIffPA shift unshift zero outside s t')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-permutation-equivalent',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual efficient and simple permutation enumeration are permutations of one another with multiplicities, via PA-bounded snoc induction, finite insertion trace and commuting insertions.'})
