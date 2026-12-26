import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const host="import Mathlib.Data.Vector.MapLemmas\nimport Mathlib.Data.List.Rotate\nimport Mathlib.Data.List.Basic\nimport Replay\n"+read('survey/ScopeListSums.lean.inc')+"\n"+read('survey/ScopeListFoldMore.lean.inc')+"\n"+read('survey/ScopeListModPA.lean.inc')+"\n"+read('survey/ScopeListRotate.lean.inc')+"\n"+read('survey/ScopeListRotateCompose.lean.inc')+"\n"+read('survey/ScopeListRotateSlow.lean.inc')+"\n"+read('survey/ScopeListRotateRel.lean.inc')+"\n"+read('survey/ScopeListRotateMap.lean.inc')+"\n"+read('survey/ScopeListRotateReverse.lean.inc')+"\n"+read('survey/ScopeListRotateNodup.lean.inc')+"\n"+read('survey/ScopeListVectorIndexes.lean.inc')+"\n"+read('survey/ScopeListVectorFunctions.lean.inc')+"\n"+read('survey/ScopeListVectorDefs.lean.inc')+'\n'+read('survey/ScopeListVectorPmap.lean.inc')+'\n'+read('survey/ScopeListVectorMapCompose.lean.inc')
const cases=[
  [
    "pmap_nil",
    "List.Vector.pmap_nil",
    "∀ {α:Type u} {β:Type v} {p:α→Prop} (f:(a:α)→p a→β) (hp:∀ x∈(@List.Vector.nil α).toList,p x),Peanlib.ScopeListSum.vecPmap f List.Vector.nil hp=List.Vector.nil",
    "\n  intro α β p f hp\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecPmapNil outside f hp"
  ],
  [
    "pmap_cons",
    "List.Vector.pmap_cons",
    "∀ {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (a:α) (v:List.Vector α n) (hp:∀ x∈(List.Vector.cons a v).toList,p x),Peanlib.ScopeListSum.vecPmap f (List.Vector.cons a v) hp=List.Vector.cons (f a (hp _ (List.Mem.head _))) (Peanlib.ScopeListSum.vecPmap f v (fun x hx=>hp x (List.Mem.tail _ hx)))",
    "\n  intro α β n p f a v hp\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecPmapCons len outside shift unshift zero f a v hp"
  ],
  [
    "pmap_cons_rev",
    "List.Vector.pmap_cons'",
    "∀ {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (a:α) (v:List.Vector α n) (ha:p a) (hp:∀ x∈v.toList,p x),List.Vector.cons (f a ha) (Peanlib.ScopeListSum.vecPmap f v hp)=Peanlib.ScopeListSum.vecPmap f (List.Vector.cons a v) (Peanlib.ScopeListSum.vecPmapConsProof a v ha hp)",
    "\n  intro α β n p f a v ha hp\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  have unshift : VecUnshift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro unshift _\n    exact unshift n i h bad\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact (vecPmapCons len outside shift unshift zero f a v (vecPmapConsProof a v ha hp)).symm"
  ],
  [
    "toList_pmap",
    "List.Vector.toList_pmap",
    "∀ {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (v:List.Vector α n) (hp:∀ x∈v.toList,p x),(Peanlib.ScopeListSum.vecPmap f v hp).toList=v.toList.pmap f hp",
    "\n  intro α β n p f v hp\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecPmapListPA len outside f v hp"
  ],
  [
    "head_pmap",
    "List.Vector.head_pmap",
    "∀ {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (v:List.Vector α (n+1)) (hp:∀ x∈v.toList,p x),(Peanlib.ScopeListSum.vecPmap f v hp).head=f v.head (hp _ (Peanlib.ScopeListSum.vecHeadMem v))",
    "\n  intro α β n p f v hp\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have zero : VecZero := by\n    intro n bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro zero _\n    exact zero n bad\n  exact vecPmapHead len zero f v hp"
  ],
  [
    "tail_pmap",
    "List.Vector.tail_pmap",
    "∀ {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (v:List.Vector α (n+1)) (hp:∀ x∈v.toList,p x),(Peanlib.ScopeListSum.vecPmap f v hp).tail=Peanlib.ScopeListSum.vecPmap f v.tail (fun x hx=>hp x (Peanlib.ScopeListSum.vecTailMem v hx))",
    "\n  intro α β n p f v hp\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  have shift : VecShift := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro _ rest\n    apply rest\n    intro shift _\n    exact shift n i h bad\n  exact vecPmapTail len outside shift f v hp"
  ],
  [
    "getElem_pmap",
    "List.Vector.getElem_pmap",
    "∀ {α:Type u} {β:Type v} {n:Nat} {p:α→Prop} (f:(a:α)→p a→β) (v:List.Vector α n) (hp:∀ x∈v.toList,p x) {i:Nat} (hi:i<n),(Peanlib.ScopeListSum.vecPmap f v hp).get ⟨i,hi⟩=f (v.get ⟨i,hi⟩) (hp _ (Peanlib.ScopeListSum.vecMemberGet v ⟨i,hi⟩))",
    "\n  intro α β n p f v hp i hi\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  exact vecPmapGet len f v hp ⟨i,hi⟩"
  ],
  [
    "map_map",
    "List.Vector.map_map",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (xs:List.Vector α n) (f:β→γ) (g:α→β),Peanlib.ScopeListSum.vecMap f (Peanlib.ScopeListSum.vecMap g xs)=Peanlib.ScopeListSum.vecMap (fun x=>f (g x)) xs",
    "\n  intro α β γ n xs f g\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapMapCF len outside xs f g"
  ],
  [
    "map_pmap",
    "List.Vector.map_pmap",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (xs:List.Vector α n) {p:α→Prop} (f:β→γ) (g:(a:α)→p a→β) (H:∀ x∈xs.toList,p x),Peanlib.ScopeListSum.vecMap f (Peanlib.ScopeListSum.vecPmap g xs H)=Peanlib.ScopeListSum.vecPmap (fun x hx=>f (g x hx)) xs H",
    "\n  intro α β γ n xs p f g H\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapPmapCF len outside xs f g H"
  ],
  [
    "pmap_map",
    "List.Vector.pmap_map",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (xs:List.Vector α n) {p:β→Prop} (f:(b:β)→p b→γ) (g:α→β) (H:∀ x∈(Peanlib.ScopeListSum.vecMap g xs).toList,p x),Peanlib.ScopeListSum.vecPmap f (Peanlib.ScopeListSum.vecMap g xs) H=Peanlib.ScopeListSum.vecPmap (fun x hx=>f (g x) hx) xs (fun x hx=>H (g x) (Peanlib.ScopeListSum.vecMapMemCF g xs hx))",
    "\n  intro α β γ n xs p f g H\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecPmapMapCF len outside xs f g H"
  ],
  [
    "map2_map_left",
    "List.Vector.map₂_map_left",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {n:Nat} (xs:List.Vector α n) (ys:List.Vector β n) (f:γ→β→ζ) (g:α→γ),Peanlib.ScopeListSum.vecMapTwo f (Peanlib.ScopeListSum.vecMap g xs) ys=Peanlib.ScopeListSum.vecMapTwo (fun x y=>f (g x) y) xs ys",
    "\n  intro α β γ ζ n xs ys f g\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoLeftCF len outside xs ys f g"
  ],
  [
    "map2_map_right",
    "List.Vector.map₂_map_right",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {n:Nat} (xs:List.Vector α n) (ys:List.Vector β n) (f:α→γ→ζ) (g:β→γ),Peanlib.ScopeListSum.vecMapTwo f xs (Peanlib.ScopeListSum.vecMap g ys)=Peanlib.ScopeListSum.vecMapTwo (fun x y=>f x (g y)) xs ys",
    "\n  intro α β γ ζ n xs ys f g\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapTwoRightCF len outside xs ys f g"
  ],
  [
    "map_map2",
    "List.Vector.map_map₂",
    "∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {n:Nat} (xs:List.Vector α n) (ys:List.Vector β n) (f:γ→ζ) (g:α→β→γ),Peanlib.ScopeListSum.vecMap f (Peanlib.ScopeListSum.vecMapTwo g xs ys)=Peanlib.ScopeListSum.vecMapTwo (fun x y=>f (g x y)) xs ys",
    "\n  intro α β γ ζ n xs ys f g\n  have len : VecLenUnique := by\n    intro n m h1 h2\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro len _\n    exact bad (len n m h1 h2)\n  have outside : VecOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro outside _\n    exact outside n i h bad\n  exact vecMapOfTwoCF len outside xs ys f g"
  ]
]
await groupedCohort({stage:process.argv[2],taskId:"scope_list_vector_indexes",cohort:"list-vector-pmap",sharedReceipt:"list-vector-indexes",host,cases,description:"PA finite domain, exact indexed dependent-map and map composition on actual arbitrary carrier vectors through pointwise checked access."})
