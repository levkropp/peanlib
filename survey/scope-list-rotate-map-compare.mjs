import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+'\n'+read('survey/ScopeListRotateCompose.lean.inc')+'\n'+read('survey/ScopeListRotateSlow.lean.inc')+'\n'+read('survey/ScopeListRotateRel.lean.inc')+'\n'+read('survey/ScopeListRotateMap.lean.inc')
const cases=[
  [
    "back_elem",
    "List.getElem_eq_getElem_rotate",
    "∀ {α:Type u} (l:List α) (n i:Nat) (hi:i<l.length),l.get ⟨i,hi⟩=(l.rotate n).get ⟨(l.length-n%l.length+i)%l.length,Peanlib.ScopeListSum.rotBackIndex l n i hi⟩",
    "\n  intro α l n i hi\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  have inv : RotInverse := by\n    intro m n r d x hr ed hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ inv\n    exact bad (inv m n r d x hr ed hx)\n  exact rotGetBackValue small red wrap comp inv l n i hi"
  ],
  [
    "back_get",
    "List.get_eq_get_rotate",
    "∀ {α:Type u} (l:List α) (n:Nat) (i:Fin l.length),l.get i=(l.rotate n).get ⟨(l.length-n%l.length+i.val)%l.length,Peanlib.ScopeListSum.rotBackIndex l n i.val i.isLt⟩",
    "\n  intro α l n i\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  have inv : RotInverse := by\n    intro m n r d x hr ed hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ inv\n    exact bad (inv m n r d x hr ed hx)\n  exact rotGetBackValue small red wrap comp inv l n i.val i.isLt"
  ],
  [
    "rep",
    "List.rotate_replicate",
    "∀ {α:Type u} (a:α) (n k:Nat),(List.replicate n a).rotate k=List.replicate n a",
    "\n  intro α a n k\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotRepValue small red wrap a n k"
  ],
  [
    "self_rep",
    "List.rotate_eq_self_iff_eq_replicate",
    "∀ {α:Type u} [Nonempty α] {l:List α},(∀ n,l.rotate n=l)↔∃ a:α,l=List.replicate l.length a",
    "\n  intro α inst l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotAllSelfRep small red wrap l"
  ],
  [
    "one_rep",
    "List.rotate_one_eq_self_iff_eq_replicate",
    "∀ {α:Type u} [Nonempty α] {l:List α},l.rotate 1=l↔∃ a:α,l=List.replicate l.length a",
    "\n  intro α inst l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  have comp : RotCompose := by\n    intro m i n j r x y hr hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro comp _\n    exact bad (comp m i n j r x y hr hx hy)\n  exact rotOneSelfRep small red wrap comp l"
  ],
  [
    "map",
    "List.map_rotate",
    "∀ {α:Type u} {β:Type v} (f:α→β) (l:List α) (n:Nat),(l.rotate n).map f=(l.map f).rotate n",
    "\n  intro α β f l n\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact (rotMapValue small red wrap f l n).symm"
  ],
  [
    "is_map",
    "List.IsRotated.map",
    "∀ {α:Type u} {β:Type v} {l r:List α},l.IsRotated r→∀ f:α→β,(l.map f).IsRotated (r.map f)",
    "\n  intro α β l r h f\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotIsMap small red wrap h f"
  ],
  [
    "zip",
    "List.zipWith_rotate_distrib",
    "∀ {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (n:Nat),l.length=r.length→(List.zipWith f l r).rotate n=List.zipWith f (l.rotate n) (r.rotate n)",
    "\n  intro α β γ f l r n h\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have red : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have wrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro wrap _\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotZipValue small red wrap f l r n h"
  ],
  [
    "zip_one",
    "List.zipWith_rotate_one",
    "∀ {α:Type u} {β:Type v} (f:α→α→β) (x y:α) (l:List α),List.zipWith f (x::y::l) ((x::y::l).rotate 1)=f x y::List.zipWith f (y::l) (l++[x])",
    "\n  intro α β f x y l\n  have small : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  rw [rotOneValue small x (y::l)]\n  rfl"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_rotate_composition",cohort:"list-rotate-map",sharedReceipt:"list-rotate-compose",host,cases,description:"Full PA cyclic finite index and inverse correspondence, transported to arbitrary finite sequences under map/zip/replicate and exact pointwise native values; direct stock original source theorem imports."})
