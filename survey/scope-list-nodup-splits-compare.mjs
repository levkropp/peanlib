import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Nodup\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListNodupIndex.lean.inc')+'\n'+read('survey/ScopeListNodupAppendMap.lean.inc')+'\n'+read('survey/ScopeListNodupTransform.lean.inc')+'\n'+read('survey/ScopeListNodupSplits.lean.inc')).replaceAll('→',' → ')
const cases=[
  [
    "nodup_splits_0",
    "List.Nodup.head_eq_getLast_iff",
    "∀ {α:Type u} {l:List α},(hne:l≠[])→l.Nodup→(l.head hne=l.getLast hne↔∃ x,l=[x])",
    "\n  intro α l hne h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupHeadLastPA shift unshift zero l hne h"
  ],
  [
    "nodup_splits_1",
    "List.Nodup.eq_of_head_mem_of_suffix",
    "∀ {α:Type u} {l t:List α},l.IsSuffix t→∀ {hne:t≠[]},t.head hne∈l→t.Nodup→l=t",
    "\n  intro α l t hs hne hm hn\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupHeadSuffixPA shift unshift zero l t hs hne hm hn"
  ],
  [
    "nodup_splits_2",
    "List.Nodup.eq_of_getLast_mem_of_prefix",
    "∀ {α:Type u} {l t:List α},l.IsPrefix t→∀ {hne:t≠[]},t.getLast hne∈l→t.Nodup→l=t",
    "\n  intro α l t hs hne hm hn\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupLastPrefixPA shift unshift zero l t hs hne hm hn"
  ],
  [
    "nodup_splits_3",
    "List.Nodup.prefix_of_head_mem_of_infix",
    "∀ {α:Type u} {l t:List α},l.IsInfix t→∀ {hne:t≠[]},t.head hne∈l→t.Nodup→l.IsPrefix t",
    "\n  intro α l t hs hne hm hn\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupHeadInfixPA shift unshift zero l t hs hne hm hn"
  ],
  [
    "nodup_splits_4",
    "List.Nodup.suffix_of_getLast_mem_of_infix",
    "∀ {α:Type u} {l t:List α},l.IsInfix t→∀ {hne:t≠[]},t.getLast hne∈l→t.Nodup→l.IsSuffix t",
    "\n  intro α l t hs hne hm hn\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupLastInfixPA shift unshift zero l t hs hne hm hn"
  ],
  [
    "nodup_splits_5",
    "List.Nodup.eq_of_head_mem_of_getLast_mem_of_infix",
    "∀ {α:Type u} {l t:List α},l.IsInfix t→∀ {hne:t≠[]},t.head hne∈l→t.getLast hne∈l→t.Nodup→l=t",
    "\n  intro α l t hs hne hh hl hn\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupLastPrefixPA shift unshift zero l t (nodupHeadInfixPA shift unshift zero l t hs hne hh hn) hne hl hn"
  ],
  [
    "nodup_splits_6",
    "List.nodup_iff_sublist",
    "∀ {α:Type u} {l:List α},l.Nodup↔∀ a,¬([a,a]:List α).Sublist l",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupNoDoublePA shift unshift zero l"
  ],
  [
    "nodup_splits_7",
    "List.rel_nodup",
    "∀ {α:Type u} {β:Type v} {r:α→β→Prop},Relator.BiUnique r→Relator.LiftFun (List.Forall₂ r) (fun x y=>x↔y) List.Nodup List.Nodup",
    "\n  intro α β r inj l t h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact nodupRelPA shift unshift zero r inj l t h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-nodup-splits",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native no-duplicate finite prefixes/suffixes/infixes and actual head/last read witnesses, distinctness of repeated-element sublists, and heterogeneous unique relation transport through PA finite index checks."})
