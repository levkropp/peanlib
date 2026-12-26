import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+'\n'+read('survey/ScopeListRotateCompose.lean.inc')+'\n'+read('survey/ScopeListRotateSlow.lean.inc')+'\n'+read('survey/ScopeListRotateRel.lean.inc')+'\n'+read('survey/ScopeListRotateMap.lean.inc')+'\n'+read('survey/ScopeListRotateNodup.lean.inc')+'\n'+read('survey/ScopeListCyclicPermutations.lean.inc')
const cases=[
  [
    "len_cons",
    "List.length_cyclicPermutations_cons",
    "∀ {α:Type u} (a:α) (l:List α),(a::l).cyclicPermutations.length=l.length+1",
    "\n  intro α a l\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycLenCons size a l"
  ],
  [
    "len",
    "List.length_cyclicPermutations_of_ne_nil",
    "∀ {α:Type u} (l:List α),l≠[]→l.cyclicPermutations.length=l.length",
    "\n  intro α l h\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycLen size l h"
  ],
  [
    "nonempty",
    "List.cyclicPermutations_ne_nil",
    "∀ {α:Type u} (l:List α),l.cyclicPermutations≠[]",
    "\n  intro α l\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycNonempty size l"
  ],
  [
    "get_elem",
    "List.getElem_cyclicPermutations",
    "∀ {α:Type u} (l:List α) (n:Nat) (hi:n<l.cyclicPermutations.length),l.cyclicPermutations.get ⟨n,hi⟩=l.rotate n",
    "\n  intro α l n hi\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycGet small multiple size l n hi"
  ],
  [
    "get",
    "List.get_cyclicPermutations",
    "∀ {α:Type u} (l:List α) (n:Fin l.cyclicPermutations.length),l.cyclicPermutations.get n=l.rotate n.val",
    "\n  intro α l n\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycGet small multiple size l n.val n.isLt"
  ],
  [
    "head",
    "List.head_cyclicPermutations",
    "∀ {α:Type u} (l:List α),l.cyclicPermutations.head (Peanlib.ScopeListSum.rotCycNonempty (fun _ _ _ ht hd=>Nat.succ.inj (hd.trans ht)) l)=l",
    "\n  intro α l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycHead small multiple size l"
  ],
  [
    "head_opt",
    "List.head?_cyclicPermutations",
    "∀ {α:Type u} (l:List α),l.cyclicPermutations.head?=some l",
    "\n  intro α l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycHeadOpt small multiple size l"
  ],
  [
    "inj",
    "List.cyclicPermutations_injective",
    "∀ {α:Type u},Function.Injective (@List.cyclicPermutations α)",
    "\n  intro α l r h\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycInjective small multiple size l r h"
  ],
  [
    "eq",
    "List.cyclicPermutations_inj",
    "∀ {α:Type u} {l r:List α},l.cyclicPermutations=r.cyclicPermutations↔l=r",
    "\n  intro α l r\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact ⟨rotCycInjective small multiple size l r,congrArg List.cyclicPermutations⟩"
  ],
  [
    "mem_self",
    "List.mem_cyclicPermutations_self",
    "∀ {α:Type u} (l:List α),l∈l.cyclicPermutations",
    "\n  intro α l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  exact rotCycSelfMem small multiple size l"
  ],
  [
    "mem_len",
    "List.length_mem_cyclicPermutations",
    "∀ {α:Type u} {r:List α} (l:List α),r∈l.cyclicPermutations→r.length=l.length",
    "\n  intro α r l h\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  have size : RotCyclicSize := by\n    intro m t d ht hd\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ size\n    exact bad (size m t d ht hd)\n  have part : RotPartition := by\n    intro m r d h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro part _\n    exact bad (part m r d h)\n  exact rotCycMemLen small multiple size part h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_cyclic_permutations",cohort:"list-cyclic-permutations",host,cases,description:"PA cyclic enumeration row-count and exact rotating-index graph; actual List.tails, List.inits, zipWith and dropLast native finite enumeration preserved pointwise under arbitrary-universe exact indexing, with cardinality, head and injectivity claims."})
