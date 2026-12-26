import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeListBasicMembership.lean.inc')+'\n'+read('survey/ScopeListBasicEndRead.lean.inc')+'\n'+read('survey/ScopeListSparseMatcherBitwise.lean.inc')+'\n'+read('survey/ScopeListSparseMatcher.lean.inc')+'\n'+read('survey/ScopeListBasicSparse.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_sparse_0",
    "List.forall_cons",
    "∀ {α:Type u} (p:α→Prop) (x:α) (l:List α),basicForallSparseCF p (x::l)↔p x ∧ basicForallSparseCF p l",
    "\n  intro α p x l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicForallConsPA shift unshift zero p x l"
  ],
  [
    "basic_sparse_1",
    "List.forall_append",
    "∀ {α:Type u} {p:α→Prop} {l t:List α},basicForallSparseCF p (l++t)↔basicForallSparseCF p l ∧ basicForallSparseCF p t",
    "\n  intro α p l t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicForallAppendPA shift unshift zero outside p l t"
  ],
  [
    "basic_sparse_2",
    "List.forall_iff_forall_mem",
    "∀ {α:Type u} {p:α→Prop} {l:List α},basicForallSparseCF p l↔∀ x∈l,p x",
    "\n  intro α p l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicForallMemPA shift unshift zero p l"
  ],
  [
    "basic_sparse_3",
    "List.Forall.imp",
    "∀ {α:Type u} {p q:α→Prop},(∀ x,p x→q x)→∀ {l:List α},basicForallSparseCF p l→basicForallSparseCF q l",
    "\n  intro α p q h l hp\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (basicForallMemPA shift unshift zero q l).mpr (fun x hx=>h x ((basicForallMemPA shift unshift zero p l).mp hp x hx))"
  ],
  [
    "basic_sparse_4",
    "List.forall_map_iff",
    "∀ {α:Type u} {β:Type v} {l:List α} {p:β→Prop} (f:α→β),basicForallSparseCF p (l.map f)↔basicForallSparseCF (p∘f) l",
    "\n  intro α β l p f\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicForallMapPA shift unshift zero p f l"
  ],
  [
    "basic_sparse_5",
    "List.getLastI_eq_getLast?_getD",
    "∀ {α:Type u} [Inhabited α] (l:List α),basicLastISparseCF l=l.getLast?.getD default",
    "\n  intro α inst l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLastIOptPA unshift l"
  ],
  [
    "basic_sparse_6",
    "List.getLastI_eq_getLast?",
    "∀ {α:Type u} [Inhabited α] (l:List α),basicLastISparseCF l=l.getLast?.getD default",
    "\n  intro α inst l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicLastIOptPA unshift l"
  ],
  [
    "basic_sparse_7",
    "List.ext_getElem!",
    "∀ {α:Type u} {l t:List α} [Inhabited α],l.length=t.length→(∀ i,basicBangSparseCF l i=basicBangSparseCF t i)→l=t",
    "\n  intro α l t inst h he\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicBangExtPA shift unshift zero l t h he"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-sparse",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native List.Forall, getLastI and getElem! full original source types via kernel-defeq clean sparse recursors replacing irrelevant constructor-tag proof axioms, with actual PA finite indexed membership/read transport."})
