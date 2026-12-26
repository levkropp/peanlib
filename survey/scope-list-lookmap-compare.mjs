import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicReverse','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFold','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListLookmap']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Lookmap\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['lookmap_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('_private.Mathlib.Data.List.Lookmap.0.List.lookmap.go_append','∀ {α:Type u} (f:α→Option α) (l:List α) (acc:Array α),List.lookmap.go f l acc=acc.toListAppend (l.lookmap f)','α f l acc','exact lookmapGoAppendPA shift unshift zero f l acc'),
c('List.lookmap_nil','∀ {α:Type u} (f:α→Option α),([]:List α).lookmap f=[]','α f','exact lookmapEqScanPA shift unshift zero f []'),
c('List.lookmap_cons_none','∀ {α:Type u} (f:α→Option α) {a:α} (l:List α),f a=none→(a::l).lookmap f=a::l.lookmap f','α f a l h','rw [lookmapConsPA shift unshift zero,h]'),
c('List.lookmap_cons_some','∀ {α:Type u} (f:α→Option α) {a b:α} (l:List α),f a=some b→(a::l).lookmap f=b::l','α f a b l h','rw [lookmapConsPA shift unshift zero,h]'),
c('List.lookmap_cons','∀ {α:Type u} (f:α→Option α) {a:α} {l:List α},(a::l).lookmap f=match f a with | none=>a::l.lookmap f | some b=>b::l','α f a l','exact lookmapConsPA shift unshift zero f a l'),
c('List.lookmap_some','∀ {α:Type u} (l:List α),l.lookmap some=l','α l','exact lookmapIdPA shift unshift zero some (fun _ _ h=>Option.some.inj h) l'),
c('List.lookmap_none','∀ {α:Type u} (l:List α),l.lookmap (fun _=>none)=l','α l','exact lookmapIdPA shift unshift zero (fun _=>none) (fun _ _ h=>(nomatch h)) l'),
c('List.lookmap_congr','∀ {α:Type u} {f g:α→Option α} {l:List α},(∀ a∈l,f a=g a)→l.lookmap f=l.lookmap g','α f g l h','exact lookmapCongrPA shift unshift zero f g l h'),
c('List.lookmap_of_forall_not','∀ {α:Type u} (f:α→Option α) {l:List α},(∀ a∈l,f a=none)→l.lookmap f=l','α f l h','exact (lookmapCongrPA shift unshift zero f (fun _=>none) l h).trans (lookmapIdPA shift unshift zero (fun _=>none) (fun _ _ h=>(nomatch h)) l)'),
c('List.lookmap_map_eq','∀ {α:Type u} {β:Type v} (f:α→Option α) (g:α→β),(∀ a,∀ b∈f a,g a=g b)→∀ l:List α,(l.lookmap f).map g=l.map g','α β f g h l','exact lookmapMapPA shift unshift zero f g h l'),
c("List.lookmap_id'","∀ {α:Type u} (f:α→Option α),(∀ a,∀ b∈f a,a=b)→∀ l:List α,l.lookmap f=l",'α f h l','exact lookmapIdPA shift unshift zero f h l'),
c('List.length_lookmap','∀ {α:Type u} (f:α→Option α) (l:List α),(l.lookmap f).length=l.length','α f l','exact lookmapLengthPA shift unshift zero f l'),
c('List.perm_lookmap','∀ {α:Type u} (f:α→Option α) {l r:List α},l.Pairwise (fun a b=>∀ c∈f a,∀ d∈f b,a=b∧c=d)→l.Perm r→(l.lookmap f).Perm (r.lookmap f)','α f l r h p','exact lookmapPermPA shift unshift zero f h p')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-lookmap',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native Array-backed first-successful update, PA-indexed array fold prefix and accumulator correspondence, mapping/congruence/length and permutation transport.'})
