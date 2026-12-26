import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+'\n'+read('survey/ScopeListRotateCompose.lean.inc')+'\n'+read('survey/ScopeListRotateSlow.lean.inc')+'\n'+read('survey/ScopeListRotateRel.lean.inc')+'\n'+read('survey/ScopeListRotateMap.lean.inc')+'\n'+read('survey/ScopeListRotateNodup.lean.inc')+'\n'+read('survey/ScopeListCyclicPermutations.lean.inc')+'\n'+read('survey/ScopeListCyclicRelations.lean.inc')+'\n'+read('survey/ScopeListCyclicFinal.lean.inc')
const cases=[
  [
    "form_cons",
    "List.cyclicPermutations_cons",
    "∀ {α:Type u} (a:α) (l:List α),(a::l).cyclicPermutations=Peanlib.ScopeListSum.rotCycZip (a::l)",
    "\n  intro α a l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycNativeForm small multiple size (a::l) (fun h=>by cases h)"
  ],
  [
    "form",
    "List.cyclicPermutations_of_ne_nil",
    "∀ {α:Type u} (l:List α),l≠[]→l.cyclicPermutations=Peanlib.ScopeListSum.rotCycZip l",
    "\n  intro α l h\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycNativeForm small multiple size l h"
  ],
  [
    "is_range",
    "List.isRotated_iff_mem_map_range",
    "∀ {α:Type u} {l r:List α},l.IsRotated r↔r∈(List.range (l.length+1)).map (fun n=>l.rotate n)",
    "\n  intro α l r\n  have idem : RotIdem := by\n    intro n m r x hn hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro idem _\n    exact bad (idem n m r x hn hx)\n  have part : RotPartition := by\n    intro m r d h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro part _\n    exact bad (part m r d h)\n  exact rotIsRangeValue idem part l r"
  ],
  [
    "getlast",
    "List.IsRotated.cons_getLast_dropLast",
    "∀ {α:Type u} (l:List α) (h:l≠[]),(l.getLast h::l.dropLast).IsRotated l",
    "\n  intro α l h\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  exact rotLastIsRot small multiple l h"
  ],
  [
    "drop_tail",
    "List.IsRotated.dropLast_tail",
    "∀ {α:Type u} {l:List α} (h:l≠[]),l.head h=l.getLast h→l.dropLast.IsRotated l.tail",
    "\n  intro α l h e\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  exact rotDropTailIsRot small multiple l h e"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_cyclic_permutations",cohort:"list-cyclic-final",sharedReceipt:"list-cyclic-permutations",host,cases,description:"PA finite cyclic enumeration size/index proof for actual entrywise zipped tails/inits implementation; bounded rotation witness computed by native List.range, and PA cyclic append/partition laws transport head-last/drop-tail rotations."})
