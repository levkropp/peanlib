import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+'\n'+read('survey/ScopeListRotateCompose.lean.inc')
const cases=[
  [
    "len",
    "List.length_rotate",
    "∀ {α:Type u} (l:List α) (n:Nat),(l.rotate n).length=l.length",
    "\n  intro α l n\n  have part : RotPartition := by\n    intro m r d h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro part _\n    exact bad (part m r d h)\n  exact rotLengthPA part l n"
  ],
  [
    "compose",
    "List.rotate_rotate",
    "∀ {α:Type u} (l:List α) (n m:Nat),(l.rotate n).rotate m=l.rotate (n+m)",
    "\n  intro α l n m\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  exact rotComposeValue small red wrap comp l n m"
  ],
  [
    "multiple",
    "List.rotate_length_mul",
    "∀ {α:Type u} (l:List α) (n:Nat),l.rotate (l.length*n)=l",
    "\n  intro α l n\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  exact rotMultipleValue multiple l n"
  ],
  [
    "length",
    "List.rotate_length",
    "∀ {α:Type u} (l:List α),l.rotate l.length=l",
    "\n  intro α l\n  have multiple : RotMultiple := by\n    intro m k x h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro multiple _\n    exact bad (multiple m k x h)\n  rw [←Nat.mul_one l.length]\n  exact rotMultipleValue multiple l 1"
  ],
  [
    "inj",
    "List.rotate_injective",
    "∀ {α:Type u} (n:Nat),Function.Injective (fun l:List α=>l.rotate n)",
    "\n  intro α n l r h\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  have inv : RotInverse := by\n    intro m n r d x hr ed hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ inv\n    exact bad (inv m n r d x hr ed hx)\n  exact rotInjectiveValue small red wrap comp inv n l r h"
  ],
  [
    "eq_eq",
    "List.rotate_eq_rotate",
    "∀ {α:Type u} {l r:List α} {n:Nat},l.rotate n=r.rotate n ↔ l=r",
    "\n  intro α l r n\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  have inv : RotInverse := by\n    intro m n r d x hr ed hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ inv\n    exact bad (inv m n r d x hr ed hx)\n  exact ⟨rotInjectiveValue small red wrap comp inv n l r,congrArg (fun t:List α=>t.rotate n)⟩"
  ],
  [
    "eq_iff",
    "List.rotate_eq_iff",
    "∀ {α:Type u} {l r:List α} {n:Nat},l.rotate n=r ↔ l=r.rotate (r.length-n%r.length)",
    "\n  intro α l r n\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  have inv : RotInverse := by\n    intro m n r d x hr ed hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ inv\n    exact bad (inv m n r d x hr ed hx)\n  exact rotEqIffValue small red wrap comp inv n l r"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_rotate_composition",cohort:"list-rotate-compose",host,cases,description:"PA finite modular index permutation composition and inverse, residue-zero multiples, and finite index partition length. Native arbitrary carrier list equality by optional-index induction and full original theorem type fresh audit."})
