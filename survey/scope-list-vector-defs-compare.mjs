import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')
const cases=[
  [
    "head_cons",
    "List.Vector.head_cons",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).head=a",
    "\n  intro α n a v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecHeadConsValue zero a v"
  ],
  [
    "tail_cons",
    "List.Vector.tail_cons",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).tail=v",
    "\n  intro α n a v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecTailConsValue outside shift a v"
  ],
  [
    "cons_head_tail",
    "List.Vector.cons_head_tail",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),List.Vector.cons v.head v.tail=v",
    "\n  intro α n v\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecDecomp zero v"
  ],
  [
    "map_nil",
    "List.Vector.map_nil",
    "∀ {α:Type u} {β:Type v} (f:α→β),Peanlib.ScopeListSum.vecMap f List.Vector.nil=List.Vector.nil",
    "\n  intro α β f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapNilValue outside f"
  ],
  [
    "map_cons",
    "List.Vector.map_cons",
    "∀ {α:Type u} {β:Type v} {n:Nat} (f:α→β) (a:α) (v:List.Vector α n),Peanlib.ScopeListSum.vecMap f (List.Vector.cons a v)=List.Vector.cons (f a) (Peanlib.ScopeListSum.vecMap f v)",
    "\n  intro α β n f a v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMapConsValue len outside shift unshift zero f a v"
  ],
  [
    "eq",
    "List.Vector.eq",
    "∀ {α:Type u} {n:Nat} (a b:List.Vector α n),a.toList=b.toList→a=b",
    "\n  intro α n a b h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecToListInjective outside a b h"
  ],
  [
    "eq_nil",
    "List.Vector.eq_nil",
    "∀ {α:Type u} (v:List.Vector α 0),v=List.Vector.nil",
    "\n  intro α v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))"
  ],
  [
    "toList_mk",
    "List.Vector.toList_mk",
    "∀ {α:Type u} {n:Nat} (l:List α) (h:l.length=n),(show List.Vector α n from ⟨l,h⟩).toList=l",
    "\n  intro α n l h\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecToListMkValue len outside l h"
  ],
  [
    "toList_nil",
    "List.Vector.toList_nil",
    "∀ {α:Type u},(@List.Vector.nil α).toList=[]",
    "\n  intro α\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecEmptyValue outside List.Vector.nil"
  ],
  [
    "toList_length",
    "List.Vector.toList_length",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n),v.toList.length=n",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecLenValue len v"
  ],
  [
    "toList_cons",
    "List.Vector.toList_cons",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).toList=a::v.toList",
    "\n  intro α n a v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecConsValPA len outside shift zero a v"
  ],
  [
    "toList_append",
    "List.Vector.toList_append",
    "∀ {α:Type u} {n m:Nat} (v:List.Vector α n) (r:List.Vector α m),(Peanlib.ScopeListSum.vecAppend v r).toList=v.toList++r.toList",
    "\n  intro α n m v r\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have left : VecAppendLeft := by\n    intro n m i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro left _\n    exact left n m i h bad\n  have right : VecAppendRight := by\n    intro n m i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ right\n    exact right n m i h bad\n  exact vecAppendListPA len outside left right v r"
  ],
  [
    "toList_drop",
    "List.Vector.toList_drop",
    "∀ {α:Type u} {n m:Nat} (v:List.Vector α m),(Peanlib.ScopeListSum.vecDrop n v).toList=v.toList.drop n",
    "\n  intro α n m v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have right : VecAppendRight := by\n    intro n m i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ right\n    exact right n m i h bad\n  exact vecDropListPA len outside right n v"
  ],
  [
    "toList_take",
    "List.Vector.toList_take",
    "∀ {α:Type u} {n m:Nat} (v:List.Vector α m),(Peanlib.ScopeListSum.vecTake n v).toList=v.toList.take n",
    "\n  intro α n m v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecTakeListPA len outside n v"
  ],
  [
    "getElem_def",
    "List.Vector.getElem_def",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Nat) {hi:i<n},v.get ⟨i,hi⟩=v.toList.get ⟨i,v.property.symm ▸ hi⟩",
    "\n  intro α n v i hi\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecGetListPA len v ⟨i,hi⟩"
  ],
  [
    "toList_getElem",
    "List.Vector.toList_getElem",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Nat) {hi:i<v.toList.length},v.toList.get ⟨i,hi⟩=v.get ⟨i,v.property ▸ hi⟩",
    "\n  intro α n v i hi\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact (vecGetListPA len v ⟨i,v.property ▸ hi⟩).symm"
  ],
  [
    "get_append_cons_zero",
    "List.Vector.get_append_cons_zero",
    "∀ {α:Type u} {m n:Nat} {x:α} (xs:List.Vector α n) (ys:List.Vector α m),(Peanlib.ScopeListSum.vecAppend (List.Vector.cons x xs) ys).get ⟨0,Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) (Nat.le_add_right _ _)⟩=x",
    "\n  intro α m n x xs ys\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  have left : VecAppendLeft := by\n    intro n m i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro left _\n    exact left n m i h bad\n  exact vecAppendConsZero len zero left x xs ys"
  ],
  [
    "get_append_cons_succ",
    "List.Vector.get_append_cons_succ",
    "∀ {α:Type u} {m n:Nat} {x:α} (xs:List.Vector α n) (ys:List.Vector α m) {i:Fin (n+m)} {h:i.val+1<(n+1)+m},(Peanlib.ScopeListSum.vecAppend (List.Vector.cons x xs) ys).get ⟨i.val+1,h⟩=(Peanlib.ScopeListSum.vecAppend xs ys).get i",
    "\n  intro α m n x xs ys i h\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecAppendConsSucc len shift x xs ys i h"
  ],
  [
    "append_nil",
    "List.Vector.append_nil",
    "∀ {α:Type u} {n:Nat} (xs:List.Vector α n),Peanlib.ScopeListSum.vecAppend xs List.Vector.nil=xs",
    "\n  intro α n xs\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAppendNilValue outside xs"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-defs",sharedReceipt:"list-vector-indexes",host,cases,description:"PA finite vector index domain and append partition / drop offset / take bound correspondence, pointwise native list-vector proofs."})
