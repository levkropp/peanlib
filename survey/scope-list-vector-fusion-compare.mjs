import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.MapLemmas\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorAccum.lean.inc')+'\n'+read('survey/ScopeListVectorFuse.lean.inc')+'\n'+read('survey/ScopeListVectorAccumSwap.lean.inc')
const cases=[
  [
    "fuse_unary",
    "List.Vector.mapAccumr_mapAccumr",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (f₁:β→σ₁→σ₁×γ) (f₂:α→σ₂→σ₂×β),Peanlib.ScopeListSum.vecAccum f₁ (Peanlib.ScopeListSum.vecAccum f₂ xs s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccum (fun x s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ σ₁ σ₂ n s₁ s₂ xs f₁ f₂\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseUnary outside xs f₁ f₂ s₁ s₂"
  ],
  [
    "accum_before_map",
    "List.Vector.mapAccumr_map",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (xs:List.Vector α n) (f₁:β→σ→σ×γ) {s:σ} (f₂:α→β),Peanlib.ScopeListSum.vecAccum f₁ (Peanlib.ScopeListSum.vecMap f₂ xs) s=Peanlib.ScopeListSum.vecAccum (fun x t=>f₁ (f₂ x) t) xs s",
    "\n  intro α β γ σ n xs f₁ s f₂\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumBeforeMap outside xs f₁ f₂ s"
  ],
  [
    "map_after_accum",
    "List.Vector.map_mapAccumr",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (xs:List.Vector α n) (f₂:α→σ→σ×β) {s:σ} (f₁:β→γ),Peanlib.ScopeListSum.vecMap f₁ (Peanlib.ScopeListSum.vecAccum f₂ xs s).2=(Peanlib.ScopeListSum.vecAccum (fun x t=>let r:=f₂ x t;(r.1,f₁ r.2)) xs s).2",
    "\n  intro α β γ σ n xs f₂ s f₁\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapAfterAccum outside xs f₁ f₂ s"
  ],
  [
    "fuse_Left",
    "List.Vector.mapAccumr₂_mapAccumr_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ (Peanlib.ScopeListSum.vecAccum f₂ xs s₂).2 ys s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 y s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ ζ σ₁ σ₂ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseLeft len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "fuse_Right",
    "List.Vector.mapAccumr₂_mapAccumr_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ xs (Peanlib.ScopeListSum.vecAccum f₂ ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y s=>let r₂:=f₂ y s.2;let r₁:=f₁ x r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ ζ σ₁ σ₂ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseRight len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "fuse_InnerTwo",
    "List.Vector.mapAccumr_mapAccumr₂",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccum f₁ (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y s=>let r₂:=f₂ x y s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ ζ σ₁ σ₂ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseInnerTwo len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "fuse_TwoLL",
    "List.Vector.mapAccumr₂_mapAccumr₂_left_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→α→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 xs s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 x s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseTwoLL len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "fuse_TwoLR",
    "List.Vector.mapAccumr₂_mapAccumr₂_left_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 ys s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 y s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseTwoLR len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "fuse_TwoRL",
    "List.Vector.mapAccumr₂_mapAccumr₂_right_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ xs (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ x r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseTwoRL len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "fuse_TwoRR",
    "List.Vector.mapAccumr₂_mapAccumr₂_right_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:β→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ ys (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ y r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2)",
    "\n  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumFuseTwoRR len outside xs ys f₁ f₂ s₁ s₂"
  ],
  [
    "ignore_left",
    "List.Vector.mapAccumr₂_unused_input_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→σ→σ×γ) (g:β→σ→σ×γ),(∀ a b s,f a b s=g b s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccum g ys s",
    "\n  intro α β γ σ n s xs ys f g h\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoIgnoreLeft len outside xs ys f g s h"
  ],
  [
    "ignore_right",
    "List.Vector.mapAccumr₂_unused_input_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→σ→σ×γ) (g:α→σ→σ×γ),(∀ a b s,f a b s=g a s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccum g xs s",
    "\n  intro α β γ σ n s xs ys f g h\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoIgnoreRight len outside xs ys f g s h"
  ],
  [
    "map2_comm",
    "List.Vector.map₂_comm",
    "∀ {α:Type u} {β:Type v} {n:Nat} (xs ys:List.Vector α n) (f:α→α→β),(∀ a b,f a b=f b a)→Peanlib.ScopeListSum.vecMapTwo f xs ys=Peanlib.ScopeListSum.vecMapTwo f ys xs",
    "\n  intro α β n xs ys f h\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoSwap len outside xs ys f f h"
  ],
  [
    "accum2_comm",
    "List.Vector.mapAccumr₂_comm",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {s:σ} (xs ys:List.Vector α n) (f:α→α→σ→σ×β),(∀ a b s,f a b s=f b a s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccumTwo f ys xs s",
    "\n  intro α β σ n s xs ys f h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoSwap outside xs ys f f s h"
  ],
  [
    "map2_flip",
    "List.Vector.map₂_flip",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (xs:List.Vector α n) (ys:List.Vector β n) (f:α→β→γ),Peanlib.ScopeListSum.vecMapTwo f xs ys=Peanlib.ScopeListSum.vecMapTwo (fun b a=>f a b) ys xs",
    "\n  intro α β γ n xs ys f\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoSwap len outside xs ys f _ (fun _ _=>rfl)"
  ],
  [
    "accum2_flip",
    "List.Vector.mapAccumr₂_flip",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} (xs:List.Vector α n) (ys:List.Vector β n) (f:α→β→σ→σ×γ),Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccumTwo (fun b a=>f a b) ys xs s",
    "\n  intro α β γ σ n s xs ys f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoSwap outside xs ys f _ s (fun _ _ _=>rfl)"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-fusion",sharedReceipt:"list-vector-indexes",host,cases,description:"Finite state-machine fusion and elimination for actual vector right accumulator semantics; PA checked finite index/length domain and native list recursion preserve both states and exact output."})
