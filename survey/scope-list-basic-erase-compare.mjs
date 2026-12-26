import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeListBasicReverse.lean.inc')+'\n'+read('survey/ScopeListBasicFold.lean.inc')+'\n'+read('survey/ScopeListBasicMembership.lean.inc')+'\n'+read('survey/ScopeListBasicElem.lean.inc')+'\n'+read('survey/ScopeListBasicErase.lean.inc')).replaceAll('→',' → ')+'\nuniverse u v w z\n'
const cases=[
  [
    "basic_erase_0",
    "List.map_erase",
    "∀ {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f:α→β},Function.Injective f→∀ {a:α} (l:List α),(l.erase a).map f=(l.map f).erase (f a)",
    "\n  intro α β ba la bb lb f inj a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicMapErasePA shift unshift zero f inj a l"
  ],
  [
    "basic_erase_1",
    "List.map_foldl_erase",
    "∀ {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f:α→β},Function.Injective f→∀ {l t:List α},(t.foldl List.erase l).map f=t.foldl (fun l a=>l.erase (f a)) (l.map f)",
    "\n  intro α β ba la bb lb f inj l t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicMapFoldErasePA shift unshift zero f inj l t"
  ],
  [
    "basic_erase_2",
    "List.erase_getElem",
    "∀ {α:Type u} [BEq α] [LawfulBEq α] {l:List α} {i:Nat} (hi:i<l.length),(l.erase (l.get ⟨i,hi⟩)).Perm (l.eraseIdx i)",
    "\n  intro α ba la l i hi\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicEraseGetPermPA unshift l i hi"
  ],
  [
    "basic_erase_3",
    "List.map_diff",
    "∀ {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f:α→β},Function.Injective f→∀ {l t:List α},(l.diff t).map f=(l.map f).diff (t.map f)",
    "\n  intro α β ba la bb lb f inj l t\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  exact basicMapDiffPA shift unshift zero f inj l t"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-erase",sharedReceipt:"list-sort-insert-core",host,cases,description:"Native generic finite list delete/value-map commuting, fold deletion state trace, difference under injection and actual index deletion permutation via PA checked first/shifted finite reads."})
