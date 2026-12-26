import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListSublistsAllGraph']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.Sublists\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['sublists_all_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]



const cases=[
c('List.sublists_nil','∀ {α:Type u},([]:List α).sublists=[[]]','α','exact subAllNilPA shift zero'),
c('List.sublists_singleton','∀ {α:Type u} (a:α),[a].sublists=[[],[a]]','α a','exact subAllSinglePA shift zero a'),
c('List.sublists_cons','∀ {α:Type u} (a:α) (l:List α),(a::l).sublists=l.sublists.flatMap (fun x=>[x,a::x])','α a l','exact subAllConsPA shift zero a l'),
c('List.sublists_append','∀ {α:Type u} (l r:List α),(l++r).sublists=r.sublists.flatMap (fun x=>l.sublists.map (fun s=>s++x))','α l r','exact subAllAppendPA shift unshift zero l r'),
c('List.sublists_concat','∀ {α:Type u} (l:List α) (a:α),(l++[a]).sublists=l.sublists++l.sublists.map (fun s=>s++[a])','α l a','exact subAllConcatPA shift unshift zero l a'),
c('List.sublists_map','∀ {α:Type u} {β:Type v} (f:α→β) (l:List α),(l.map f).sublists=l.sublists.map (List.map f)','α β f l','exact subAllMapPA shift unshift zero f l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-sublists-all-graph',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual interleaved finite subsequence enumeration and append/map interchange via PA finite map and append index correspondence, explicit recursive enumeration trace.'})
