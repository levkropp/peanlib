import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListInsertIdx','ScopeListOffDiagFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.OffDiag\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['offdiag_final_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]



const cases=[
c('List.offDiag_cons_perm','∀ {α:Type u} (a:α) (l:List α),(a::l).offDiag.Perm (l.map (fun x=>(a,x))++l.map (fun x=>(x,a))++l.offDiag)','α a l','exact offDiagConsPA shift unshift zero a l'),
c('List.map_prodMap_offDiag','∀ {α:Type u} {β:Type v} (f:α→β) (l:List α),l.offDiag.map (Prod.map f f)=(l.map f).offDiag','α β f l','exact offDiagMapPA shift unshift zero f l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-offdiag-final',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native off-diagonal ordered pairs: exact recursive disjoint-index row arrangement under permutation and mapping arbitrary finite sequences. PA indexed reads and append reassociation.'})
