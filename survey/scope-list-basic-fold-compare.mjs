import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host=("import Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListNodupIndexBase.lean.inc')+'\n'+read('survey/ScopeListBasicIndexes.lean.inc')+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeListBasicReverse.lean.inc')+'\n'+read('survey/ScopeListBasicFold.lean.inc')).replaceAll('→',' → ')+'\nuniverse u v w z\n'
const cases=[
  [
    "basic_fold_0",
    "List.foldl_ext",
    "∀ {α:Type u} {β:Type v} (f g:α→β→α) (a:α) {l:List β},(∀ a:α,∀ b∈l,f a b=g a b)→l.foldl f a=l.foldl g a",
    "\n  intro α β f g a l h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicFoldlExtPA unshift f g a l h"
  ],
  [
    "basic_fold_1",
    "List.foldr_ext",
    "∀ {α:Type u} {β:Type v} (f g:α→β→β) (b:β) {l:List α},(∀ a∈l,∀ b:β,f a b=g a b)→l.foldr f b=l.foldr g b",
    "\n  intro α β f g b l h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i j h bad\n  exact basicFoldrExtPA shift unshift zero strict comp f g b l h"
  ],
  [
    "basic_fold_2",
    "List.foldl_concat",
    "∀ {α:Type u} {β:Type v} (f:β→α→β) (b:β) (a:α) (l:List α),(l++[a]).foldl f b=f (l.foldl f b) a",
    "\n  intro α β f b a l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicFoldlConcatPA unshift f b a l"
  ],
  [
    "basic_fold_3",
    "List.foldr_concat",
    "∀ {α:Type u} {β:Type v} (f:α→β→β) (b:β) (a:α) (l:List α),(l++[a]).foldr f b=l.foldr f (f a b)",
    "\n  intro α β f b a l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i j h bad\n  exact basicFoldrConcatPA shift zero strict comp f b a l"
  ],
  [
    "basic_fold_4",
    "List.foldl_fixed'",
    "∀ {α:Type u} {β:Type v} {f:α→β→α} {a:α},(∀ b,f a b=a)→∀ l:List β,l.foldl f a=a",
    "\n  intro α β f a h l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicFoldlFixedPA unshift f a h l"
  ],
  [
    "basic_fold_5",
    "List.foldr_fixed'",
    "∀ {α:Type u} {β:Type v} {f:α→β→β} {b:β},(∀ a,f a b=b)→∀ l:List α,l.foldr f b=b",
    "\n  intro α β f b h l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  exact basicFoldrFixedPA shift unshift zero strict f b h l"
  ],
  [
    "basic_fold_6",
    "List.foldl_fixed",
    "∀ {α:Type u} {β:Type v} {a:α} (l:List β),l.foldl (fun a _=>a) a=a",
    "\n  intro α β a l\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicFoldlFixedPA unshift (fun a _=>a) a (fun _=>rfl) l"
  ],
  [
    "basic_fold_7",
    "List.foldr_fixed",
    "∀ {α:Type u} {β:Type v} {b:β} (l:List α),l.foldr (fun _ b=>b) b=b",
    "\n  intro α β b l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  exact basicFoldrFixedPA shift unshift zero strict (fun _ b=>b) b (fun _=>rfl) l"
  ],
  [
    "basic_fold_8",
    "List.reverse_foldl",
    "∀ {α:Type u} {l:List α},(l.foldl (fun t h=>h::t) []).reverse=l",
    "\n  intro α l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i j h bad\n  exact basicReverseFoldConsPA shift zero comp l"
  ],
  [
    "basic_fold_9",
    "List.foldl_hom₂",
    "∀ {ι:Type z} {α:Type u} {β:Type v} {γ:Type w} (l:List ι) (f:α→β→γ) (op1:α→ι→α) (op2:β→ι→β) (op3:γ→ι→γ) (a:α) (b:β),(∀ a b i,f (op1 a i) (op2 b i)=op3 (f a b) i)→l.foldl op3 (f a b)=f (l.foldl op1 a) (l.foldl op2 b)",
    "\n  intro ι α β γ l f op1 op2 op3 a b h\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicFoldlHomPA unshift l f op1 op2 op3 a b h"
  ],
  [
    "basic_fold_10",
    "List.foldr_hom₂",
    "∀ {ι:Type z} {α:Type u} {β:Type v} {γ:Type w} (l:List ι) (f:α→β→γ) (op1:ι→α→α) (op2:ι→β→β) (op3:ι→γ→γ) (a:α) (b:β),(∀ a b i,f (op1 i a) (op2 i b)=op3 i (f a b))→l.foldr op3 (f a b)=f (l.foldr op1 a) (l.foldr op2 b)",
    "\n  intro ι α β γ l f op1 op2 op3 a b h\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  exact basicFoldrHomPA shift unshift zero strict l f op1 op2 op3 a b h"
  ],
  [
    "basic_fold_11",
    "List.injective_foldl_comp",
    "∀ {α:Type u} {l:List (α→α)} {f:α→α},(∀ g∈l,Function.Injective g)→Function.Injective f→Function.Injective (l.foldl Function.comp f)",
    "\n  intro α l f h hf\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  exact basicFoldInjPA unshift l f h hf"
  ],
  [
    "basic_fold_12",
    "List.foldrM_eq_foldr",
    "∀ {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (f:α→β→m β) (b:β) (l:List α),l.foldrM f b=l.foldr (fun a mb=>mb >>= f a) (pure b)",
    "\n  intro α β m inst law f b l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  exact basicFoldrMPA shift zero strict f b l"
  ],
  [
    "basic_fold_13",
    "List.foldlM_eq_foldl",
    "∀ {α:Type u} {β:Type v} {m:Type v→Type w} [Monad m] [LawfulMonad m] (f:β→α→m β) (b:β) (l:List α),l.foldlM f b=l.foldl (fun mb a=>mb >>= fun b=>f b a) (pure b)",
    "\n  intro α β m inst law f b l\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n bad\n  have strict : SortStrict := by\n    intro i j h ne bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law i j h ne bad\n  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i j h bad\n  exact basicFoldlMPA shift zero strict comp f b l"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_sort_indexes",cohort:"list-basic-fold",sharedReceipt:"list-sort-insert-core",host,cases,description:"Full native finite generic list fold extensional/fixed-state/homomorphism laws via PA-certified prefix index trace transition, reverse fold transport and native lawful monadic reassociation."})
