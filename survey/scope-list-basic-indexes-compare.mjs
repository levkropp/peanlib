import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_index_0",
    "List.length_pos_of_ne_nil",
    "∀ {α:Type u} {l:List α},l≠[]→0<l.length",
    "\n  intro α l h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicLengthPosPA zero l h"
  ],
  [
    "basic_index_1",
    "List.get_eq_getElem?",
    "∀ {α:Type u} (l:List α) (i:Fin l.length),l.get i=(l.rotGetOpt i.val).get (basicOptGetProofCF l i)",
    "\n  intro α l i\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicOptGetPA shift zero l i"
  ],
  [
    "basic_index_2",
    "List.exists_mem_iff_getElem",
    "∀ {α:Type u} {l:List α} {p:α→Prop},(∃ a,a∈l ∧ p a)↔∃ i:Nat,∃ h:i<l.length,p (l.get ⟨i,h⟩)",
    "\n  intro α l p\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have h:=basicExistsGetPA shift unshift zero l p\n  exact ⟨fun x=>let ⟨i,hi⟩:=h.mp x;⟨i.val,i.isLt,hi⟩,fun ⟨i,hi,hp⟩=>h.mpr ⟨⟨i,hi⟩,hp⟩⟩"
  ],
  [
    "basic_index_3",
    "List.exists_mem_iff_get",
    "∀ {α:Type u} {l:List α} {p:α→Prop},(∃ a,a∈l ∧ p a)↔∃ i:Fin l.length,p (l.get i)",
    "\n  intro α l p\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicExistsGetPA shift unshift zero l p"
  ],
  [
    "basic_index_4",
    "List.forall_mem_iff_getElem",
    "∀ {α:Type u} {l:List α} {p:α→Prop},(∀ a∈l,p a)↔∀ (i:Nat) (hi:i<l.length),p (l.get ⟨i,hi⟩)",
    "\n  intro α l p\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have h:=basicForallGetPA shift unshift zero l p\n  exact ⟨fun x i hi=>h.mp x ⟨i,hi⟩,fun x=>h.mpr (fun i=>x i.val i.isLt)⟩"
  ],
  [
    "basic_index_5",
    "List.forall_mem_iff_get",
    "∀ {α:Type u} {l:List α} {p:α→Prop},(∀ a∈l,p a)↔∀ i:Fin l.length,p (l.get i)",
    "\n  intro α l p\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicForallGetPA shift unshift zero l p"
  ],
  [
    "basic_index_6",
    "List.get_surjective_iff",
    "∀ {α:Type u} {l:List α},Function.Surjective l.get↔∀ a:α,a∈l",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicGetSurjPA shift unshift zero l"
  ],
  [
    "basic_index_7",
    "List.getElem_fin_surjective_iff",
    "∀ {α:Type u} {l:List α},Function.Surjective l.get↔∀ a:α,a∈l",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicGetSurjPA shift unshift zero l"
  ],
  [
    "basic_index_8",
    "List.getElem?_surjective_iff",
    "∀ {α:Type u} {l:List α},Function.Surjective l.rotGetOpt↔∀ a:α,a∈l",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicOptSurjPA shift unshift zero l"
  ],
  [
    "basic_index_9",
    "List.get_tail",
    "∀ {α:Type u} (l:List α) (i:Nat) (h:i<l.tail.length) (h':i+1<l.length),l.tail.get ⟨i,h⟩=l.get ⟨i+1,h'⟩",
    "\n  intro α l i hi hj\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicGetTailPA shift l i hi hj"
  ],
  [
    "basic_index_10",
    "List.getElem_mem_tail",
    "∀ {α:Type u} {k:Nat} (l:List α),k≠0→∀ hk:k<l.length,l.get ⟨k,hk⟩∈l.tail",
    "\n  intro α k l ne hk\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicGetMemTailPA unshift l k ne hk"
  ],
  [
    "basic_index_11",
    "List.getElem?_length",
    "∀ {α:Type u} (l:List α),l.rotGetOpt l.length=none",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicOptEndPA shift zero l"
  ],
  [
    "basic_index_12",
    "List.getElem_map_rev",
    "∀ {α:Type u} {β:Type v} (f:α→β) {l:List α} {n:Nat} {h:n<l.length},f (l.get ⟨n,h⟩)=(l.map f).get ⟨n,(basicMapLengthCF f l).symm ▸ h⟩",
    "\n  intro α β f l n h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicMapReadPA unshift f l n h ((basicMapLengthCF f l).symm ▸ h)"
  ],
  [
    "basic_index_13",
    "List.ext_get_iff",
    "∀ {α:Type u} {l t:List α},l=t↔l.length=t.length ∧ ∀ i (hi:i<l.length) (hj:i<t.length),l.get ⟨i,hi⟩=t.get ⟨i,hj⟩",
    "\n  intro α l t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact ⟨fun e=>by cases e;exact ⟨rfl,fun _ _ _=>rfl⟩,fun h=>basicExtGetPA shift zero l t h.1 h.2⟩"
  ],
  [
    "basic_index_14",
    "List.ext_getElem?'",
    "∀ {α:Type u} {l t:List α},(∀ n,n<max l.length t.length→l.rotGetOpt n=t.rotGetOpt n)→l=t",
    "\n  intro α l t h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have u : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  exact basicExtOptPA shift zero s u l t h"
  ],
  [
    "basic_index_15",
    "List.ext_getElem?_iff'",
    "∀ {α:Type u} {l t:List α},l=t↔∀ n,n<max l.length t.length→l.rotGetOpt n=t.rotGetOpt n",
    "\n  intro α l t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have s : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  have u : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n m h bad\n  exact ⟨fun e=>by cases e;intro n h;exact rfl,basicExtOptPA shift zero s u l t⟩"
  ],
  [
    "basic_index_16",
    "List.eq_cons_of_length_one",
    "∀ {α:Type u} {l:List α},∀ h:l.length=1,l=[l.get ⟨0,show 0<l.length from h.symm ▸ Nat.succ_pos 0⟩]",
    "\n  intro α l h\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLengthOnePA zero shift l h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-indexes",sharedReceipt:"list-sort-insert-core",host,cases,description:"Full native List finite element, optional read and member quantifier/surjectivity equivalences, map read/shift and length-bounded extensionality via PA certified finite index successor and comparison transport."})
