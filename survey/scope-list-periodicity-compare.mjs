import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListPeriodicity']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.PeriodicityLemma\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['period_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('List.hasPeriod_iff_getElem?','∀ {α:Type u} {p:Nat} {w:List α},w.HasPeriod p↔∀ i:Nat,i<w.length-p→w.rotGetOpt i=w.rotGetOpt (i+p)','α p w','exact periodIndexSubPA shift unshift zero w p'),
c('List.hasPeriod_zero','∀ {α:Type u} (w:List α),w.HasPeriod 0','α w','exact (periodIndexPA shift unshift zero w 0).mpr (fun _ _=>rfl)'),
c('List.hasPeriod_of_length_le','∀ {α:Type u} (w:List α) (p:Nat),w.length≤p→w.HasPeriod p','α w p h','exact periodLargePA shift unshift zero w p h'),
c('List.hasPeriod_empty','∀ {α:Type u} (p:Nat),([]:List α).HasPeriod p','α p','exact periodLargePA shift unshift zero [] p (Nat.zero_le p)'),
c('List.HasPeriod.getElem?_mod','∀ {α:Type u} (p i:Nat) (w:List α),w.HasPeriod p→i<w.length→w.rotGetOpt (i%p)=w.rotGetOpt i','α p i w h hi','exact periodModReadPA shift unshift zero w p i h hi'),
c('List.hasPeriod_iff_forall_getElem?_mod','∀ {α:Type u} {p:Nat} {w:List α},w.HasPeriod p↔∀ i:Nat,i<w.length→w.rotGetOpt i=w.rotGetOpt (i%p)','α p w','exact periodModIffPA shift unshift zero w p'),
c('List.HasPeriod.factor','∀ {α:Type u} {l w r:List α} {p:Nat},(l++w++r).HasPeriod p→w.HasPeriod p','α l w r p h','exact periodFactorPA shift unshift zero l w r p h'),
c('List.HasPeriod.infix','∀ {α:Type u} {l w:List α} {p:Nat},w.HasPeriod p→l.IsInfix w→l.HasPeriod p','α l w p h g','obtain ⟨pre,post,e⟩:=g\nsubst w\nexact periodFactorPA shift unshift zero pre l post p h'),
c('List.HasPeriod.drop_prefix','∀ {α:Type u} {w:List α} (p:Nat),w.HasPeriod p→(w.drop p).IsPrefix w','α w p h','apply (periodPrefixReadPA shift unshift zero (w.drop p) w).mpr\nintro i hi\nhave hb:i+p<w.length:=(periodShiftBoundPA shift unshift zero i p w.length).mp (by rw [← List.length_drop];exact hi)\nexact ((periodDropReadCF w p i).trans (congrArg w.rotGetOpt (Nat.add_comm p i))).trans ((periodIndexPA shift unshift zero w p).mp h i hb).symm'),
c('List.HasPeriod.take_append','∀ {α:Type u} (p n:Nat) (w:List α),p∣n→n≤w.length→w.HasPeriod p→(w.take n++w).HasPeriod p','α p n w hd hn h','exact periodExtendPA shift unshift zero w p n hd hn h'),
c('List.HasPeriod.drop_of_hasPeriod_add','∀ {α:Type u} {q k:Nat} {w:List α},w.HasPeriod q→w.HasPeriod (k+q)→(w.drop q).HasPeriod k','α q k w h g','exact periodDropAddPA shift unshift zero w q k h g')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-periodicity',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native finite list periods established by PA indexed prefix/drop relations, modulo quotient/remainder and finite repetition, factor translation, and divisibility-based extension.'})
