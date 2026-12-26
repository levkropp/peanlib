import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicReverse','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFold','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermutationMap','ScopeListPermutationPrime','ScopeListPermutationEquivalent','ScopeListPermBasicRel','ScopeListPermBasicOperations','ScopeListFoldDuality','ScopeListDependentRecGraph']
let host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Fold\nimport Mathlib.Data.List.Induction\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have strict : SortStrict := by\n    intro n m h ne bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(7)+'    intro law _\n    exact law n m h ne bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['list_dependent_rec_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
host += '\nnamespace Peanlib.ScopeListSum\n'
for(const [n,tp] of [['shift','VecShift'],['zero','VecZero']]) {host += 'theorem dep_'+n+' : '+tp+' := by\n'+pr+'  exact '+n+'\n'}
host += 'end Peanlib.ScopeListSum\n'
const R='reverseRecCF dep_shift dep_zero'
const B='bidirRecCF dep_shift dep_zero'
const cases=[
c('List.reverseRec_concat',`∀ {α:Type u} {motive:List α→Sort v} (x:α) (xs:List α) (nil:motive []) (step:∀ l a,motive l→motive (l++[a])),${R} nil step (xs++[x])=step xs x (${R} nil step xs)`,'α motive x xs nil step','exact reverseRecConcatPA shift zero nil step xs x'),
c('List.reverseRecOn_concat',`∀ {α:Type u} {motive:List α→Sort v} (x:α) (xs:List α) (nil:motive []) (step:∀ l a,motive l→motive (l++[a])),${R} nil step (xs++[x])=step xs x (${R} nil step xs)`,'α motive x xs nil step','exact reverseRecConcatPA shift zero nil step xs x')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-dependent-rec-graph',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native dependent list right recursion: actual WellFounded.Nat.fix over finite list length with PA arithmetic descent and dependent dropLast/getLast transport.'})
