import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicReverse','ScopeListPalindrome']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Palindrome\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have strict : SortStrict := by\n    intro n m h ne bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(7)+'    intro law _\n    exact law n m h ne bad\n'+'  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['palindrome_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('List.Palindrome.reverse_eq','∀ {α:Type u} {l:List α},l.Palindrome→l.reverse=l','α l h','exact palReversePA shift zero strict comp h'),
c('List.Palindrome.of_reverse_eq','∀ {α:Type u} {l:List α},l.reverse=l→l.Palindrome','α l h','exact palOfReversePA shift unshift zero strict comp h'),
c('List.Palindrome.iff_reverse_eq','∀ {α:Type u} {l:List α},l.Palindrome↔l.reverse=l','α l','exact ⟨palReversePA shift zero strict comp,palOfReversePA shift unshift zero strict comp⟩'),
c('List.Palindrome.append_reverse','∀ {α:Type u} (l:List α),(l++l.reverse).Palindrome','α l','exact palAppendReversePA shift unshift zero strict comp l'),
c('List.Palindrome.map','∀ {α:Type u} {β:Type v} {l:List α} (f:α→β),l.Palindrome→(l.map f).Palindrome','α β l f h','exact palMapPA shift unshift zero strict comp f h')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-palindrome',sharedReceipt:'list-sort-insert-core',host,cases,description:'Original arbitrary-carrier Palindrome inductive predicate equivalence with reverse, finite mirrored endpoint decomposition, right append cancellation by indexed PA extensionality, append reverse and map.'})
