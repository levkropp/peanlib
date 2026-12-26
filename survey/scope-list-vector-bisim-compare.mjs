import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.MapLemmas\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorAccum.lean.inc')+'\n'+read('survey/ScopeListVectorBisim.lean.inc')
const cases=[
  [
    "bisim",
    "List.Vector.mapAccumr_bisim",
    "∀ {α:Type u} {β:Type v} {σ₁:Type w} {σ₂:Type z} {n:Nat} {xs:List.Vector α n} {f₁:α→σ₁→σ₁×β} {f₂:α→σ₂→σ₂×β} {s₁:σ₁} {s₂:σ₂} (R:σ₁→σ₂→Prop),R s₁ s₂→(∀ {s:σ₁} {q:σ₂} (a:α),R s q→R (f₁ a s).1 (f₂ a q).1∧(f₁ a s).2=(f₂ a q).2)→R (Peanlib.ScopeListSum.vecAccum f₁ xs s₁).1 (Peanlib.ScopeListSum.vecAccum f₂ xs s₂).1∧(Peanlib.ScopeListSum.vecAccum f₁ xs s₁).2=(Peanlib.ScopeListSum.vecAccum f₂ xs s₂).2",
    "\n  intro α β σ₁ σ₂ n xs f₁ f₂ s₁ s₂ R h0 hR\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumBisim outside xs f₁ f₂ s₁ s₂ R h0 hR"
  ],
  [
    "bisim_tail",
    "List.Vector.mapAccumr_bisim_tail",
    "∀ {α:Type u} {β:Type v} {σ₁:Type w} {σ₂:Type z} {n:Nat} {xs:List.Vector α n} {f₁:α→σ₁→σ₁×β} {f₂:α→σ₂→σ₂×β} {s₁:σ₁} {s₂:σ₂}, (∃ R:σ₁→σ₂→Prop,R s₁ s₂∧∀ {s:σ₁} {q:σ₂} (a:α),R s q→R (f₁ a s).1 (f₂ a q).1∧(f₁ a s).2=(f₂ a q).2)→(Peanlib.ScopeListSum.vecAccum f₁ xs s₁).2=(Peanlib.ScopeListSum.vecAccum f₂ xs s₂).2",
    "\n  intro α β σ₁ σ₂ n xs f₁ f₂ s₁ s₂ h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  obtain ⟨R,h0,hR⟩:=h\n  exact (vecAccumBisim outside xs f₁ f₂ s₁ s₂ R h0 hR).2"
  ],
  [
    "bisim2",
    "List.Vector.mapAccumr₂_bisim",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} {xs:List.Vector α n} {ys:List.Vector β n} {f₁:α→β→σ₁→σ₁×γ} {f₂:α→β→σ₂→σ₂×γ} {s₁:σ₁} {s₂:σ₂} (R:σ₁→σ₂→Prop),R s₁ s₂→(∀ {s:σ₁} {q:σ₂} (a:α) (b:β),R s q→R (f₁ a b s).1 (f₂ a b q).1∧(f₁ a b s).2=(f₂ a b q).2)→R (Peanlib.ScopeListSum.vecAccumTwo f₁ xs ys s₁).1 (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).1∧(Peanlib.ScopeListSum.vecAccumTwo f₁ xs ys s₁).2=(Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2",
    "\n  intro α β γ σ₁ σ₂ n xs ys f₁ f₂ s₁ s₂ R h0 hR\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoBisim outside xs ys f₁ f₂ s₁ s₂ R h0 hR"
  ],
  [
    "bisim2_tail",
    "List.Vector.mapAccumr₂_bisim_tail",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} {xs:List.Vector α n} {ys:List.Vector β n} {f₁:α→β→σ₁→σ₁×γ} {f₂:α→β→σ₂→σ₂×γ} {s₁:σ₁} {s₂:σ₂}, (∃ R:σ₁→σ₂→Prop,R s₁ s₂∧∀ {s:σ₁} {q:σ₂} (a:α) (b:β),R s q→R (f₁ a b s).1 (f₂ a b q).1∧(f₁ a b s).2=(f₂ a b q).2)→(Peanlib.ScopeListSum.vecAccumTwo f₁ xs ys s₁).2=(Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2",
    "\n  intro α β γ σ₁ σ₂ n xs ys f₁ f₂ s₁ s₂ h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  obtain ⟨R,h0,hR⟩:=h\n  exact (vecAccumTwoBisim outside xs ys f₁ f₂ s₁ s₂ R h0 hR).2"
  ],
  [
    "map_eq_accum",
    "List.Vector.map_eq_mapAccumr",
    "∀ {α:Type u} {β:Type v} {n:Nat} {xs:List.Vector α n} {f:α→β},Peanlib.ScopeListSum.vecMap f xs=(Peanlib.ScopeListSum.vecAccum (fun x (_:Unit)=>((),f x)) xs ()).2",
    "\n  intro α β n xs f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapAccumUnit outside f xs"
  ],
  [
    "accum_eq_map",
    "List.Vector.mapAccumr_eq_map",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {xs:List.Vector α n} {f:α→σ→σ×β} {s₀:σ} (S:σ→Prop),S s₀→(∀ a s,S s→S (f a s).1)→(∀ a s t,S s→S t→(f a s).2=(f a t).2)→(Peanlib.ScopeListSum.vecAccum f xs s₀).2=Peanlib.ScopeListSum.vecMap (fun x=>(f x s₀).2) xs",
    "\n  intro α β σ n xs f s₀ S h0 closure out\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumStateMap outside xs f s₀ S h0 closure out"
  ],
  [
    "map2_eq_accum2",
    "List.Vector.map₂_eq_mapAccumr₂",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} {xs:List.Vector α n} {ys:List.Vector β n} {f:α→β→γ},Peanlib.ScopeListSum.vecMapTwo f xs ys=(Peanlib.ScopeListSum.vecAccumTwo (fun x y (_:Unit)=>((),f x y)) xs ys ()).2",
    "\n  intro α β γ n xs ys f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoAccumUnit outside f xs ys"
  ],
  [
    "accum2_eq_map2",
    "List.Vector.mapAccumr₂_eq_map₂",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {xs:List.Vector α n} {ys:List.Vector β n} {f:α→β→σ→σ×γ} {s₀:σ} (S:σ→Prop),S s₀→(∀ a b s,S s→S (f a b s).1)→(∀ a b s t,S s→S t→(f a b s).2=(f a b t).2)→(Peanlib.ScopeListSum.vecAccumTwo f xs ys s₀).2=Peanlib.ScopeListSum.vecMapTwo (fun x y=>(f x y s₀).2) xs ys",
    "\n  intro α β γ σ n xs ys f s₀ S h0 closure out\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoStateMap outside xs ys f s₀ S h0 closure out"
  ],
  [
    "accum_const",
    "List.Vector.mapAccumr_eq_map_of_constant_state",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {xs:List.Vector α n} (f:α→σ→σ×β) (s:σ),(∀ a,(f a s).1=s)→Peanlib.ScopeListSum.vecAccum f xs s=(s,Peanlib.ScopeListSum.vecMap (fun x=>(f x s).2) xs)",
    "\n  intro α β σ n xs f s h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumConst outside xs f s h"
  ],
  [
    "accum2_const",
    "List.Vector.mapAccumr₂_eq_map₂_of_constant_state",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→σ→σ×γ) (s:σ),(∀ a b,(f a b s).1=s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=(s,Peanlib.ScopeListSum.vecMapTwo (fun x y=>(f x y s).2) xs ys)",
    "\n  intro α β γ σ n xs ys f s h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoConst outside xs ys f s h"
  ],
  [
    "accum_unused",
    "List.Vector.mapAccumr_eq_map_of_unused_state",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {xs:List.Vector α n} (f:α→σ→σ×β) (g:α→β) (s:σ),(∀ a s,(f a s).2=g a)→(Peanlib.ScopeListSum.vecAccum f xs s).2=Peanlib.ScopeListSum.vecMap g xs",
    "\n  intro α β σ n xs f g s h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumUnused outside xs f g s h"
  ],
  [
    "accum2_unused",
    "List.Vector.mapAccumr₂_eq_map₂_of_unused_state",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→σ→σ×γ) (g:α→β→γ) (s:σ),(∀ a b s,(f a b s).2=g a b)→(Peanlib.ScopeListSum.vecAccumTwo f xs ys s).2=Peanlib.ScopeListSum.vecMapTwo (fun x y=>(f x y s).2) xs ys",
    "\n  intro α β γ σ n xs ys f g s h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoUnused outside xs ys f g s h"
  ],
  [
    "accum_redundant",
    "List.Vector.mapAccumr_redundant_pair",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {s:σ} {xs:List.Vector α n} (f:α→(σ×σ)→(σ×σ)×β),(∀ x s,(f x (s,s)).1.1=(f x (s,s)).1.2)→(Peanlib.ScopeListSum.vecAccum f xs (s,s)).2=(Peanlib.ScopeListSum.vecAccum (fun x t=>((f x (t,t)).1.1,(f x (t,t)).2)) xs s).2",
    "\n  intro α β σ n s xs f h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumRedPair outside xs f s h"
  ],
  [
    "accum2_redundant",
    "List.Vector.mapAccumr₂_redundant_pair",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→(σ×σ)→(σ×σ)×γ),(∀ x y s,(f x y (s,s)).1.1=(f x y (s,s)).1.2)→(Peanlib.ScopeListSum.vecAccumTwo f xs ys (s,s)).2=(Peanlib.ScopeListSum.vecAccumTwo (fun x y t=>((f x y (t,t)).1.1,(f x y (t,t)).2)) xs ys s).2",
    "\n  intro α β γ σ n s xs ys f h\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoRedPair outside xs ys f s h"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-bisim",sharedReceipt:"list-vector-indexes",host,cases,description:"Native arbitrary-universe finite right accumulator bisimulation and state reduction over exact original source signatures, realized through PA finite vector index extensionality."})
