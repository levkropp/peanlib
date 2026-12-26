import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListBasicReverse','ScopeListBasicFold','ScopeListPalindrome','ScopeListDropRightWhileGraph']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.Palindrome\nimport Mathlib.Data.List.DropRight\nimport Mathlib.Data.List.TakeWhile\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const strict="  have strict : SortStrict := by\n    intro i j h neq bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro strict _\n    exact strict i j h neq bad\n"
const c=(source,type,intro,proof)=>['drop_right_while_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+strict+'  '+proof.replaceAll('\n','\n  ')]


const cases=[
c('List.rdrop_nil','∀ {α:Type u} (n:Nat),List.rdrop ([]:List α) n=[]','α n','exact dwRdropNilPA shift zero n'),
c('List.rtake_nil','∀ {α:Type u} (n:Nat),List.rtake ([]:List α) n=[]','α n','exact dwRtakeNilPA shift zero n'),
c('List.rdropWhile_nil','∀ {α:Type u} (p:α→Bool),List.rdropWhile p []=[]','α p','exact dwRdropWhileNilPA shift zero p'),
c('List.rtakeWhile_nil','∀ {α:Type u} (p:α→Bool),List.rtakeWhile p []=[]','α p','exact dwRtakeWhileNilPA shift zero p'),
c('List.rdropWhile_concat','∀ {α:Type u} (p:α→Bool) (l:List α) (x:α),List.rdropWhile p (l++[x])=if p x then List.rdropWhile p l else l++[x]','α p l x','exact dwDropConcatPA shift zero strict comp p l x'),
c('List.rtakeWhile_concat','∀ {α:Type u} (p:α→Bool) (l:List α) (x:α),List.rtakeWhile p (l++[x])=if p x then List.rtakeWhile p l++[x] else []','α p l x','exact dwTakeConcatPA shift zero strict comp p l x'),
c('List.rdropWhile_concat_pos','∀ {α:Type u} (p:α→Bool) (l:List α) (x:α),p x→List.rdropWhile p (l++[x])=List.rdropWhile p l','α p l x h','rw [dwDropConcatPA shift zero strict comp,if_pos h]'),
c('List.rdropWhile_concat_neg','∀ {α:Type u} (p:α→Bool) (l:List α) (x:α),¬p x→List.rdropWhile p (l++[x])=l++[x]','α p l x h','rw [dwDropConcatPA shift zero strict comp,if_neg h]'),
c('List.rtakeWhile_concat_pos','∀ {α:Type u} (p:α→Bool) (l:List α) (x:α),p x→List.rtakeWhile p (l++[x])=List.rtakeWhile p l++[x]','α p l x h','rw [dwTakeConcatPA shift zero strict comp,if_pos h]'),
c('List.rtakeWhile_concat_neg','∀ {α:Type u} (p:α→Bool) (l:List α) (x:α),¬p x→List.rtakeWhile p (l++[x])=[]','α p l x h','rw [dwTakeConcatPA shift zero strict comp,if_neg h]'),
c('List.rdropWhile_singleton','∀ {α:Type u} (p:α→Bool) (x:α),List.rdropWhile p [x]=if p x then [] else [x]','α p x','have e:=dwDropConcatPA shift zero strict comp p [] x\nrw [dwRdropWhileNilPA shift zero p] at e\nexact e'),
c('List.rdropWhile_prefix','∀ {α:Type u} (p:α→Bool) (l:List α),l.rdropWhile p <+: l','α p l','exact dwDropPrefixPA shift zero comp p l'),
c('List.rtakeWhile_suffix','∀ {α:Type u} (p:α→Bool) (l:List α),l.rtakeWhile p <:+ l','α p l','exact dwTakeSuffixPA shift zero comp p l'),
c('List.rdropWhile_reverse','∀ {α:Type u} (p:α→Bool) (l:List α),l.reverse.rdropWhile p=(l.dropWhile p).reverse','α p l','exact dwDropReversePA shift zero comp p l'),
c('List.rtakeWhile_reverse','∀ {α:Type u} (p:α→Bool) (l:List α),l.reverse.rtakeWhile p=(l.takeWhile p).reverse','α p l','exact dwTakeReversePA shift zero comp p l'),
c('List.rtakeWhile_eq_nil_iff','∀ {α:Type u} {p:α→Bool} {l:List α},l.rtakeWhile p=[]↔∀ hl:l≠[],¬p (l.getLast hl)','α p l','exact dwTakeNilIffPA shift zero strict comp p l'),
c('List.mem_rtakeWhile_imp','∀ {α:Type u} {p:α→Bool} {l:List α} {x:α},x∈l.rtakeWhile p→p x','α p l x h','exact dwRtakeMemPA shift unshift zero comp p l x h'),
c('List.rdropWhile_append_rtakeWhile','∀ {α:Type u} {p:α→Bool} {l:List α},l.rdropWhile p++l.rtakeWhile p=l','α p l','exact dwRightSplitPA shift zero comp p l'),
c('List.takeWhile_eq_nil_iff','∀ {α:Type u} {p:α→Bool} {l:List α},l.takeWhile p=[]↔∀ hl:0<l.length,¬p (l.get ⟨0,hl⟩)','α p l','exact dwTakeLeftNilIffPA zero p l'),
c('List.mem_takeWhile_imp','∀ {α:Type u} {p:α→Bool} {l:List α} {x:α},x∈l.takeWhile p→p x','α p l x h','exact dwTakeMemPA shift unshift zero p l x h'),
c('List.takeWhile_takeWhile','∀ {α:Type u} (p q:α→Bool) (l:List α),(l.takeWhile q).takeWhile p=l.takeWhile (fun a=>p a ∧ q a)','α p q l','exact (dwTakeComposePA shift unshift zero p q l).trans (dwTakePredCF p q l)')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-drop-right-while',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual right-sided take/drop and native Boolean prefix read graph: PA finite complement, shift and bounded reads establish append/split and takeWhile composition.'})
