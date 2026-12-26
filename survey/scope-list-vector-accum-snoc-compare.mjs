import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.Snoc\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorAccum.lean.inc')
const cases=[
  [
    "snoc_cons",
    "List.Vector.snoc_cons",
    "∀ {α:Type u} {n:Nat} {x:α} (xs:List.Vector α n) {y:α},Peanlib.ScopeListSum.vecSnoc (List.Vector.cons x xs) y=List.Vector.cons x (Peanlib.ScopeListSum.vecSnoc xs y)",
    "\n  intro α n x xs y\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecSnocConsVal outside xs x y"
  ],
  [
    "snoc_nil",
    "List.Vector.snoc_nil",
    "∀ {α:Type u} {x:α},Peanlib.ScopeListSum.vecSnoc List.Vector.nil x=List.Vector.cons x List.Vector.nil",
    "\n  intro α x\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecSnocNilVal outside x"
  ],
  [
    "reverse_cons",
    "List.Vector.reverse_cons",
    "∀ {α:Type u} {n:Nat} {x:α} (xs:List.Vector α n),Peanlib.ScopeListSum.vecReverse (List.Vector.cons x xs)=Peanlib.ScopeListSum.vecSnoc (Peanlib.ScopeListSum.vecReverse xs) x",
    "\n  intro α n x xs\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecReverseConsVal outside xs x"
  ],
  [
    "reverse_snoc",
    "List.Vector.reverse_snoc",
    "∀ {α:Type u} {n:Nat} {x:α} (xs:List.Vector α n),Peanlib.ScopeListSum.vecReverse (Peanlib.ScopeListSum.vecSnoc xs x)=List.Vector.cons x (Peanlib.ScopeListSum.vecReverse xs)",
    "\n  intro α n x xs\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecReverseSnocVal outside xs x"
  ],
  [
    "replicate_succ_to_snoc",
    "List.Vector.replicate_succ_to_snoc",
    "∀ {α:Type u} {n:Nat} (a:α),Peanlib.ScopeListSum.vecReplicate (n+1) a=Peanlib.ScopeListSum.vecSnoc (Peanlib.ScopeListSum.vecReplicate n a) a",
    "\n  intro α n a\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecRepSnocVal outside a"
  ],
  [
    "map_snoc",
    "List.Vector.map_snoc",
    "∀ {α:Type u} {β:Type v} {n:Nat} {x:α} (xs:List.Vector α n) {f:α→β},Peanlib.ScopeListSum.vecMap f (Peanlib.ScopeListSum.vecSnoc xs x)=Peanlib.ScopeListSum.vecSnoc (Peanlib.ScopeListSum.vecMap f xs) (f x)",
    "\n  intro α β n x xs f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapSnocVal outside xs x f"
  ],
  [
    "map2_snoc",
    "List.Vector.map₂_snoc",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} {x:α} (xs:List.Vector α n) (ys:List.Vector β n) {f:α→β→γ} {y:β},Peanlib.ScopeListSum.vecMapTwo f (Peanlib.ScopeListSum.vecSnoc xs x) (Peanlib.ScopeListSum.vecSnoc ys y)=Peanlib.ScopeListSum.vecSnoc (Peanlib.ScopeListSum.vecMapTwo f xs ys) (f x y)",
    "\n  intro α β γ n x xs ys f y\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoSnocVal len outside xs ys x y f"
  ],
  [
    "mapAccumr_nil",
    "List.Vector.mapAccumr_nil",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {f:α→σ→σ×β} {s:σ},Peanlib.ScopeListSum.vecAccum f List.Vector.nil s=(s,List.Vector.nil)",
    "\n  intro α β σ f s\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumNilVal outside f s"
  ],
  [
    "mapAccumr_cons",
    "List.Vector.mapAccumr_cons",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {x:α} {s:σ} (xs:List.Vector α n) {f:α→σ→σ×β},Peanlib.ScopeListSum.vecAccum f (List.Vector.cons x xs) s=let r:=Peanlib.ScopeListSum.vecAccum f xs s;let q:=f x r.1;(q.1,List.Vector.cons q.2 r.2)",
    "\n  intro α β σ n x s xs f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumConsVal outside f x xs s"
  ],
  [
    "mapAccumr_snoc",
    "List.Vector.mapAccumr_snoc",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {x:α} (xs:List.Vector α n) {f:α→σ→σ×β} {s:σ},Peanlib.ScopeListSum.vecAccum f (Peanlib.ScopeListSum.vecSnoc xs x) s=let q:=f x s;let r:=Peanlib.ScopeListSum.vecAccum f xs q.1;(r.1,Peanlib.ScopeListSum.vecSnoc r.2 q.2)",
    "\n  intro α β σ n x xs f s\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumSnocVal outside xs x f s"
  ],
  [
    "mapAccumr2_nil",
    "List.Vector.mapAccumr₂_nil",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {φ:Type z} {s:σ} {f:α→β→σ→σ×φ},Peanlib.ScopeListSum.vecAccumTwo f List.Vector.nil List.Vector.nil s=(s,List.Vector.nil)",
    "\n  intro α β σ φ s f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoNilVal outside f s"
  ],
  [
    "mapAccumr2_cons",
    "List.Vector.mapAccumr₂_cons",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {φ:Type z} {n:Nat} {x:α} {y:β} {s:σ} (xs:List.Vector α n) (ys:List.Vector β n) {f:α→β→σ→σ×φ},Peanlib.ScopeListSum.vecAccumTwo f (List.Vector.cons x xs) (List.Vector.cons y ys) s=let r:=Peanlib.ScopeListSum.vecAccumTwo f xs ys s;let q:=f x y r.1;(q.1,List.Vector.cons q.2 r.2)",
    "\n  intro α β σ φ n x y s xs ys f\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoConsVal outside f x y xs ys s"
  ],
  [
    "mapAccumr2_snoc",
    "List.Vector.mapAccumr₂_snoc",
    "∀ {α:Type u} {β:Type v} {σ:Type w} {φ:Type z} {n:Nat} {s:σ} (xs:List.Vector α n) (ys:List.Vector β n) (f:α→β→σ→σ×φ) (x:α) (y:β),Peanlib.ScopeListSum.vecAccumTwo f (Peanlib.ScopeListSum.vecSnoc xs x) (Peanlib.ScopeListSum.vecSnoc ys y) s=let q:=f x y s;let r:=Peanlib.ScopeListSum.vecAccumTwo f xs ys q.1;(r.1,Peanlib.ScopeListSum.vecSnoc r.2 q.2)",
    "\n  intro α β σ φ n s xs ys f x y\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecAccumTwoSnocVal len outside xs ys x y f s"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-accum-snoc",sharedReceipt:"list-vector-indexes",host,cases,description:"PA finite index/length domain for native snoc/reverse and recursive unary/binary right accumulator: actual state and vector output recurrences with exact original types."})
