import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['basic_final_'+source.replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.permutationsAux_nil','∀ {α:Type u} (is:List α),Peanlib.ListPermRecClean.permAuxCF [] is=[]','α is','exact (Peanlib.ListPermRecClean.auxNil is).trans (basicExtGetPA shift zero [] [] rfl (fun _ _ _=>rfl))'),
c('List.permutationsAux_cons','∀ {α:Type u} (t:α) (ts is:List α),Peanlib.ListPermRecClean.permAuxCF (t::ts) is=(Peanlib.ListPermRecClean.permCF is).foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) (Peanlib.ListPermRecClean.permAuxCF ts (t::is))','α t ts is','have e:=Peanlib.ListPermRecClean.auxCons t ts is\nexact e.trans (basicExtGetPA shift zero _ _ rfl (fun _ _ _=>rfl))'),
c('List.permutations_nil','∀ {α:Type u},Peanlib.ListPermRecClean.permCF ([]:List α)=[[]]','α','have e:Peanlib.ListPermRecClean.permCF ([]:List α)=[[]]:=congrArg (List.cons []) (Peanlib.ListPermRecClean.auxNil [])\nexact e.trans (basicExtGetPA shift zero [[]] [[]] rfl (fun _ _ _=>rfl))'),
c('List.perm_of_mem_permutationsAux','∀ {α:Type u} {ts is l:List α},l∈Peanlib.ListPermRecClean.permAuxCF ts is→l.Perm (ts++is)','α ts is l h','exact permAuxSoundPA shift unshift zero outside ts is l h'),
c('List.perm_of_mem_permutations','∀ {α:Type u} {l1 l2:List α},l1∈Peanlib.ListPermRecClean.permCF l2→l1.Perm l2','α l1 l2 h','exact permSoundPA shift unshift zero outside l2 l1 h'),
c("List.map_permutations'","∀ {α:Type u} {β:Type v} (f:α→β) (ts:List α),ts.permutations'.map (List.map f)=(ts.map f).permutations'",'α β f ts','exact permPrimeMapPA shift unshift zero f ts')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-permutation-rec',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native efficient well-founded enumeration normalized to the prior clean defeq recursor; all output lists are permutations via PA-certified insertion/decomposition; simple enumeration naturality.'})
