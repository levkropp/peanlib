import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Nodup\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListNodupIndex.lean.inc')+'\n'+read('survey/ScopeListNodupAppendMap.lean.inc')+'\n'+read('survey/ScopeListNodupTransform.lean.inc')+'\n'+read('survey/ScopeListNodupNested.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "nodup_nested_0",
    "List.nodup_flatten",
    "∀ {α:Type u} {L:List (List α)},L.flatten.Nodup↔(∀ l∈L,l.Nodup) ∧ List.Pairwise List.Disjoint L",
    "\n  intro α L\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupFlattenPA shift unshift zero L"
  ],
  [
    "nodup_nested_1",
    "List.nodup_flatMap",
    "∀ {α:Type u} {β:Type v} {l:List α} {f:α→List β},(l.flatMap f).Nodup↔(∀ x∈l,(f x).Nodup) ∧ List.Pairwise (fun a b=>List.Disjoint (f a) (f b)) l",
    "\n  intro α β l f\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupFlatMapPA shift unshift zero f l"
  ],
  [
    "nodup_nested_2",
    "List.Nodup.product",
    "∀ {α:Type u} {β:Type v} {l:List α} {t:List β},l.Nodup→t.Nodup→(l.product t).Nodup",
    "\n  intro α β l t hl ht\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupProductPA shift unshift zero l t hl ht"
  ],
  [
    "nodup_nested_3",
    "List.Nodup.sigma",
    "∀ {α:Type u} {l:List α} {σ:α→Type v} {t:∀ a,List (σ a)},l.Nodup→(∀ a,(t a).Nodup)→(l.sigma t).Nodup",
    "\n  intro α l σ t hl ht\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupSigmaPA shift unshift zero l t hl ht"
  ],
  [
    "nodup_nested_4",
    "List.Nodup.filterMap",
    "∀ {α:Type u} {β:Type v} {l:List α} {f:α→Option β},(∀ a a' b,b∈f a→b∈f a'→a=a')→l.Nodup→(l.filterMap f).Nodup",
    "\n  intro α β l f inj h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupFilterMapPA shift unshift zero f l inj h"
  ],
  [
    "nodup_nested_5",
    "List.Nodup.pmap",
    "∀ {α:Type u} {β:Type v} {P:α→Prop} {f:∀ a,P a→β} {l:List α} {H:∀ a,a∈l→P a},(∀ a ha b hb,f a ha=f b hb→a=b)→l.Nodup→(l.pmap f H).Nodup",
    "\n  intro α β P f l H inj h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupPmapPA shift unshift zero f l H inj h"
  ],
  [
    "nodup_nested_6",
    "List.nodup_attach",
    "∀ {α:Type u} {l:List α},l.attach.Nodup↔l.Nodup",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupAttachPA shift unshift zero l"
  ],
  [
    "nodup_nested_7",
    "List.Nodup.attach",
    "∀ {α:Type u} {l:List α},l.Nodup→l.attach.Nodup",
    "\n  intro α l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (nodupAttachPA shift unshift zero l).mpr h"
  ],
  [
    "nodup_nested_8",
    "List.Nodup.of_attach",
    "∀ {α:Type u} {l:List α},l.attach.Nodup→l.Nodup",
    "\n  intro α l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact (nodupAttachPA shift unshift zero l).mp h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-nodup-nested",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native finite nested-list flatten/flatMap, Cartesian/dependent products, option and dependent mapping, and attachment no-dup laws via verified PA finite index and splitting transport."})
