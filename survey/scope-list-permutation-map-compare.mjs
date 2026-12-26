import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationMap']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['basic_final_'+source.replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.map_permutationsAux','∀ {α:Type u} {β:Type v} (f:α→β) (ts is:List α),(Peanlib.ListPermRecClean.permAuxCF ts is).map (List.map f)=Peanlib.ListPermRecClean.permAuxCF (ts.map f) (is.map f)','α β f ts is','exact permMapAuxPA shift unshift zero f ts is'),
c('List.map_permutations','∀ {α:Type u} {β:Type v} (f:α→β) (ts:List α),(Peanlib.ListPermRecClean.permCF ts).map (List.map f)=Peanlib.ListPermRecClean.permCF (ts.map f)','α β f ts','exact permMapPA shift unshift zero f ts'),
c('List.permutationsAux_append','∀ {α:Type u} (is is2 ts:List α),Peanlib.ListPermRecClean.permAuxCF (is++ts) is2=(Peanlib.ListPermRecClean.permAuxCF is is2).map (fun x=>x++ts)++Peanlib.ListPermRecClean.permAuxCF ts (is.reverse++is2)','α is is2 ts','exact permAuxAppendPA shift unshift zero is is2 ts'),
c('List.permutations_append','∀ {α:Type u} (is ts:List α),Peanlib.ListPermRecClean.permCF (is++ts)=(Peanlib.ListPermRecClean.permCF is).map (fun x=>x++ts)++Peanlib.ListPermRecClean.permAuxCF ts is.reverse','α is ts','exact permAppendPA shift unshift zero is ts')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-permutation-map',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native efficient permutation enumeration map naturality and append suffix decomposition with checked finite insertion correspondence and normalized well-founded recursor.'})
