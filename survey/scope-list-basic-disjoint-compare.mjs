import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeListBasicMembership.lean.inc')+'\n'+read('survey/ScopeListBasicReverse.lean.inc')+'\n'+read('survey/ScopeListBasicDisjoint.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "basic_disjoint_0",
    "List.disjoint_pmap",
    "∀ {α:Type u} {β:Type v} {P:α→Prop} {f:∀ a,P a→β} {s t:List α} (hs:∀ a,a∈s→P a) (ht:∀ a,a∈t→P a),(∀ a b ha hb,f a ha=f b hb→a=b)→s.Disjoint t→(s.pmap f hs).Disjoint (t.pmap f ht)",
    "\n  intro α β P f s t hs ht inj h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicDisjointPmapPA shift unshift zero f s t hs ht inj h"
  ],
  [
    "basic_disjoint_1",
    "List.disjoint_map",
    "∀ {α:Type u} {β:Type v} {f:α→β} {s t:List α},Function.Injective f→s.Disjoint t→(s.map f).Disjoint (t.map f)",
    "\n  intro α β f s t inj h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicDisjointMapPA shift unshift zero f s t inj h"
  ],
  [
    "basic_disjoint_2",
    "List.Disjoint.map",
    "∀ {α:Type u} {β:Type v} {f:α→β} {s t:List α},Function.Injective f→s.Disjoint t→(s.map f).Disjoint (t.map f)",
    "\n  intro α β f s t inj h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicDisjointMapPA shift unshift zero f s t inj h"
  ],
  [
    "basic_disjoint_3",
    "List.Disjoint.of_map",
    "∀ {α:Type u} {β:Type v} {f:α→β} {s t:List α},(s.map f).Disjoint (t.map f)→s.Disjoint t",
    "\n  intro α β f s t h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicDisjointOfMapPA shift unshift zero f s t h"
  ],
  [
    "basic_disjoint_4",
    "List.Disjoint.map_iff",
    "∀ {α:Type u} {β:Type v} {f:α→β} {s t:List α},Function.Injective f→((s.map f).Disjoint (t.map f)↔s.Disjoint t)",
    "\n  intro α β f s t inj\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact ⟨basicDisjointOfMapPA shift unshift zero f s t,basicDisjointMapPA shift unshift zero f s t inj⟩"
  ],
  [
    "basic_disjoint_5",
    "List.Perm.disjoint_left",
    "∀ {α:Type u} {s t l:List α},s.Perm t→(s.Disjoint l↔t.Disjoint l)",
    "\n  intro α s t l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicDisjointPermLeftPA shift unshift zero s t l h"
  ],
  [
    "basic_disjoint_6",
    "List.Perm.disjoint_right",
    "∀ {α:Type u} {s t l:List α},s.Perm t→(l.Disjoint s↔l.Disjoint t)",
    "\n  intro α s t l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicDisjointPermRightPA shift unshift zero s t l h"
  ],
  [
    "basic_disjoint_7",
    "List.disjoint_reverse_left",
    "∀ {α:Type u} {s t:List α},s.reverse.Disjoint t↔s.Disjoint t",
    "\n  intro α s t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  exact basicDisjointPermLeftPA shift unshift zero s.reverse s t (basicReversePermPA shift zero strict s)"
  ],
  [
    "basic_disjoint_8",
    "List.disjoint_reverse_right",
    "∀ {α:Type u} {s t:List α},s.Disjoint t.reverse↔s.Disjoint t",
    "\n  intro α s t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  exact basicDisjointPermRightPA shift unshift zero t.reverse t s (basicReversePermPA shift zero strict t)"
  ],
  [
    "basic_disjoint_9",
    "List.infix_flatMap_of_mem",
    "∀ {α:Type u} {a:α} {l:List α},a∈l→∀ f:α→List α,(f a).IsInfix (l.flatMap f)",
    "\n  intro α a l h f\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicInfixFlatMapPA shift unshift zero f l a h"
  ],
  [
    "basic_disjoint_10",
    "List.lookup_graph",
    "∀ {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] (f:α→β) {a:α} {l:List α},a∈l→List.lookup a (l.map (fun x=>(x,f x)))=some (f a)",
    "\n  intro α β beq law f a l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicLookupGraphPA shift unshift zero f a l h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-disjoint",sharedReceipt:"list-sort-insert-core",host,cases,description:"Full native dependent and ordinary finite mapping disjointness, permutation and reverse membership transports, selected nested infix and actual association list lookup graph through PA finite index witnesses."})
