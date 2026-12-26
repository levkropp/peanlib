import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeListRotate.lean.inc')+`
namespace Peanlib.ScopeListSum
theorem rotCheckedSmall : RotSmall := by
  intro n m r hr hl
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro small _
  exact bad (small n m r hr hl)
theorem rotCheckedReduce : RotReduce := by
  intro i n m r x y hn hx hy
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro _ rest
  apply rest
  intro red _
  exact bad (red i n m r x y hn hx hy)
theorem rotCheckedIdem : RotIdem := by
  intro n m r x hn hx
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro idem _
  exact bad (idem n m r x hn hx)
theorem rotCheckedWrap : RotWrap := by
  intro m r d i j x hi hr ed ej hx
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ wrap
  exact bad (wrap m r d i j x hi hr ed ej hx)
end Peanlib.ScopeListSum
`
const cases=[
  [
    "mod",
    "List.rotate_mod",
    "∀ {α:Type u} (l:List α) (n:Nat), l.rotate (n%l.length)=l.rotate n",
    "\n  intro α l n\n  have rotCheckedIdem : RotIdem := by\n    intro n m r x hn hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro idem _\n    exact bad (idem n m r x hn hx)\n  exact rotModValue rotCheckedIdem l n"
  ],
  [
    "zero",
    "List.rotate_zero",
    "∀ {α:Type u} (l:List α), l.rotate 0=l",
    "\n  intro α l\n  have rotCheckedSmall : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  exact rotZeroValue rotCheckedSmall l"
  ],
  [
    "get_opt",
    "List.getElem?_rotate",
    "∀ {α:Type u} {l:List α} {n i:Nat}, i<l.length→(l.rotate n).rotGetOpt i=l.rotGetOpt ((i+n)%l.length)",
    "\n  intro α l n i hi\n  have rotCheckedSmall : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have rotCheckedReduce : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have rotCheckedWrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ wrap\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotGetValue rotCheckedSmall rotCheckedReduce rotCheckedWrap l n i hi"
  ],
  [
    "get_elem",
    "List.getElem_rotate",
    "∀ {α:Type u} (l:List α) (n i:Nat) (hi:i<(l.rotate n).length), (l.rotate n).get ⟨i,hi⟩=l.get ⟨(i+n)%l.length,Peanlib.ScopeListSum.rotOutputIndex l n i hi⟩",
    "\n  intro α l n i hi\n  have rotCheckedSmall : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have rotCheckedReduce : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have rotCheckedWrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ wrap\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotGetDirectValue rotCheckedSmall rotCheckedReduce rotCheckedWrap l n i hi"
  ],
  [
    "get",
    "List.get_rotate",
    "∀ {α:Type u} (l:List α) (n:Nat) (i:Fin (l.rotate n).length), (l.rotate n).get i=l.get ⟨(i.val+n)%l.length,Peanlib.ScopeListSum.rotOutputIndex l n i.val i.isLt⟩",
    "\n  intro α l n i\n  have rotCheckedSmall : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have rotCheckedReduce : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have rotCheckedWrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ wrap\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotGetDirectValue rotCheckedSmall rotCheckedReduce rotCheckedWrap l n i.val i.isLt"
  ],
  [
    "get_one",
    "List.get_rotate_one",
    "∀ {α:Type u} (l:List α) (i:Fin (l.rotate 1).length), (l.rotate 1).get i=l.get ⟨(i.val+1)%l.length,Peanlib.ScopeListSum.rotOutputIndex l 1 i.val i.isLt⟩",
    "\n  intro α l i\n  have rotCheckedSmall : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have rotCheckedReduce : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have rotCheckedWrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ wrap\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotGetDirectValue rotCheckedSmall rotCheckedReduce rotCheckedWrap l 1 i.val i.isLt"
  ],
  [
    "head",
    "List.head?_rotate",
    "∀ {α:Type u} {l:List α} {n:Nat},n<l.length→(l.rotate n).head?=l.rotGetOpt n",
    "\n  intro α l n hi\n  have rotCheckedSmall : RotSmall := by\n    intro n m r hr hl\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro small _\n    exact bad (small n m r hr hl)\n  have rotCheckedReduce : RotReduce := by\n    intro i n m r x y hn hx hy\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro red _\n    exact bad (red i n m r x y hn hx hy)\n  have rotCheckedWrap : RotWrap := by\n    intro m r d i j x hi hr ed ej hx\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ wrap\n    exact bad (wrap m r d i j x hi hr ed ej hx)\n  exact rotHeadValue rotCheckedSmall rotCheckedReduce rotCheckedWrap l n hi"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_rotate_index",cohort:"list-rotate-index",host,cases,description:"Full arbitrary-universe list rotation as finite modular index permutation. The independently verified PA residue graph proves both nonwrapping and wrapping index branches; native List.splitAt front/back and clean option indexing transport the actual target without extensionality or source theorem."})
