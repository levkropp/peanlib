import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Basic\nimport Mathlib.Data.Vector.Mem\nimport Mathlib.Data.Vector.Zip\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorPmap.lean.inc')+'\n'+read('survey/ScopeListVectorMem.lean.inc')+'\n'+read('survey/ScopeListVectorZip.lean.inc')
const cases=[
  [
    "get_mem",
    "List.Vector.get_mem",
    "∀ {α:Type u} {n:Nat} (i:Fin n) (v:List.Vector α n),v.get i∈v.toList",
    "\n  intro α n i v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact (vecMemGetIff len (v.get i) v).mpr ⟨i,rfl⟩"
  ],
  [
    "mem_iff_get",
    "List.Vector.mem_iff_get",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),a∈v.toList↔∃ i:Fin n,v.get i=a",
    "\n  intro α n a v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecMemGetIff len a v"
  ],
  [
    "notMem_nil",
    "List.Vector.notMem_nil",
    "∀ {α:Type u} (a:α),a∉(@List.Vector.nil α).toList",
    "\n  intro α a\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecNotMemEmpty outside a List.Vector.nil"
  ],
  [
    "notMem_zero",
    "List.Vector.notMem_zero",
    "∀ {α:Type u} (a:α) (v:List.Vector α 0),a∉v.toList",
    "\n  intro α a v\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecNotMemEmpty outside a v"
  ],
  [
    "mem_cons_iff",
    "List.Vector.mem_cons_iff",
    "∀ {α:Type u} {n:Nat} (a b:α) (v:List.Vector α n),b∈(List.Vector.cons a v).toList↔b=a∨b∈v.toList",
    "\n  intro α n a b v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMemConsIff len shift unshift zero a b v"
  ],
  [
    "mem_succ_iff",
    "List.Vector.mem_succ_iff",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α (n+1)),a∈v.toList↔a=v.head∨a∈v.tail.toList",
    "\n  intro α n a v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMemSuccIff len shift unshift zero a v"
  ],
  [
    "mem_cons_self",
    "List.Vector.mem_cons_self",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),a∈(List.Vector.cons a v).toList",
    "\n  intro α n a v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (vecMemGetIff len a _).mpr ⟨vecZeroIdx n,vecConsHeadValue zero a v⟩"
  ],
  [
    "head_mem",
    "List.Vector.head_mem",
    "∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.head∈v.toList",
    "\n  intro α n v\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (vecMemGetIff len v.head v).mpr ⟨vecZeroIdx n,vecHeadValue zero v⟩"
  ],
  [
    "mem_cons_of_mem",
    "List.Vector.mem_cons_of_mem",
    "∀ {α:Type u} {n:Nat} (a b:α) (v:List.Vector α n),b∈v.toList→b∈(List.Vector.cons a v).toList",
    "\n  intro α n a b v h\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  obtain ⟨i,e⟩:=(vecMemGetIff len b v).mp h\n  exact (vecMemGetIff len b _).mpr ⟨i.succ,(vecConsSuccValue shift a v i).trans e⟩"
  ],
  [
    "mem_of_mem_tail",
    "List.Vector.mem_of_mem_tail",
    "∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),a∈v.tail.toList→a∈v.toList",
    "\n  intro α n a v h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMemPred outside a v h"
  ],
  [
    "mem_map_iff",
    "List.Vector.mem_map_iff",
    "∀ {α:Type u} {β:Type v} {n:Nat} (b:β) (v:List.Vector α n) (f:α→β),b∈(Peanlib.ScopeListSum.vecMap f v).toList↔∃ a:α,a∈v.toList∧f a=b",
    "\n  intro α β n b v f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecMapMemIff len b v f"
  ],
  [
    "notMem_map_zero",
    "List.Vector.notMem_map_zero",
    "∀ {α:Type u} {β:Type v} (b:β) (v:List.Vector α 0) (f:α→β),b∉(Peanlib.ScopeListSum.vecMap f v).toList",
    "\n  intro α β b v f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecNotMemEmpty outside b (vecMap f v)"
  ],
  [
    "mem_map_succ_iff",
    "List.Vector.mem_map_succ_iff",
    "∀ {α:Type u} {β:Type v} {n:Nat} (b:β) (v:List.Vector α (n+1)) (f:α→β),b∈(Peanlib.ScopeListSum.vecMap f v).toList↔f v.head=b∨∃ a:α,a∈v.tail.toList∧f a=b",
    "\n  intro α β n b v f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecMapMemSuccIff len shift unshift zero b v f"
  ],
  [
    "zipWith_toList",
    "List.Vector.zipWith_toList",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (f:α→β→γ) (x:List.Vector α n) (y:List.Vector β n),(Peanlib.ScopeListSum.vecMapTwo f x y).toList=List.zipWith f x.toList y.toList",
    "\n  intro α β γ n f x y\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecZipListPA len outside f x y"
  ],
  [
    "zipWith_get",
    "List.Vector.zipWith_get",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (f:α→β→γ) (x:List.Vector α n) (y:List.Vector β n) (i:Fin n),(Peanlib.ScopeListSum.vecMapTwo f x y).get i=f (x.get i) (y.get i)",
    "\n  intro α β γ n f x y i\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecMapTwoGet len f x y i"
  ],
  [
    "zipWith_tail",
    "List.Vector.zipWith_tail",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (f:α→β→γ) (x:List.Vector α n) (y:List.Vector β n),(Peanlib.ScopeListSum.vecMapTwo f x y).tail=Peanlib.ScopeListSum.vecMapTwo f x.tail y.tail",
    "\n  intro α β γ n f x y\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecZipTailPA len outside shift f x y"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-mem-zip",sharedReceipt:"list-vector-indexes",host,cases,description:"Actual arbitrary-universe vector membership via bounded index witness, map membership and synchronized zip checked pointwise using PA finite index graph."})
