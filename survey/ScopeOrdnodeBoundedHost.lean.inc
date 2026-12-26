namespace Peanlib.OrdnodeBounded
open Ordnode Peanlib.OrdnodeTraverse
universe u

theorem nilPairIffCF {α:Type u} [Preorder α] (lo hi:Option α) : boundedCF (Ordnode.nil:Ordnode α) lo hi↔boundPairCF lo hi := by cases lo <;> cases hi <;> exact Iff.rfl

theorem weakLeftPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF t none hi :=
  (boundedListPA c t none hi).mpr (chainWeakLeftCF t.toList lo hi ((boundedListPA c t lo hi).mp h))
theorem weakRightPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF t lo none :=
  (boundedListPA c t lo none).mpr (chainWeakRightCF t.toList lo hi ((boundedListPA c t lo hi).mp h))
theorem weakBothPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF t none none :=
  weakRightPA c t none hi (weakLeftPA c t lo hi h)

theorem monoLeftPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (hi:Option α) {x y:α} (e:x≤y) (h:boundedCF t (some y) hi) : boundedCF t (some x) hi :=
  (boundedListPA c t (some x) hi).mpr (chainMonoLeftCF t.toList hi e ((boundedListPA c t (some y) hi).mp h))
theorem monoRightPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo:Option α) {x y:α} (e:x≤y) (h:boundedCF t lo (some x)) : boundedCF t lo (some y) :=
  (boundedListPA c t lo (some y)).mpr (chainMonoRightCF t.toList lo e ((boundedListPA c t lo (some x)).mp h))

theorem boundedLtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (x y:α) (h:boundedCF t (some x) (some y)) : x<y :=
  chainEndpointsCF t.toList x y ((boundedListPA c t (some x) (some y)).mp h)
theorem boundedNilPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : boundedCF (Ordnode.nil:Ordnode α) lo hi :=
  (nilPairIffCF lo hi).mpr (chainToNilCF t.toList lo hi ((boundedListPA c t lo hi).mp h))

theorem boundedTransLeftPA (c:Cert) {α:Type u} [Preorder α] (t₁ t₂:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t₁ lo (some x)) (g:boundedCF t₂ (some x) hi) : boundedCF t₂ lo hi := by
  cases lo with
  | none=>exact weakLeftPA c t₂ (some x) hi g
  | some a=>exact monoLeftPA c t₂ hi (le_of_lt (boundedLtPA c t₁ a x h)) g

theorem boundedTransRightPA (c:Cert) {α:Type u} [Preorder α] (t₁ t₂:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t₁ lo (some x)) (g:boundedCF t₂ (some x) hi) : boundedCF t₁ lo hi := by
  cases hi with
  | none=>exact weakRightPA c t₁ lo (some x) h
  | some a=>exact monoRightPA c t₁ lo (le_of_lt (boundedLtPA c t₂ x a g)) h

theorem boundedMemLtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo:Option α) (x:α) (h:boundedCF t lo (some x)) : t.All (fun a=>a<x) :=
  (allTraversePA c (fun a=>a<x) t).mpr (fun a hm=>chainMemLtPA c t.toList lo x ((boundedListPA c t lo (some x)).mp h) a hm)
theorem boundedMemGtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (hi:Option α) (x:α) (h:boundedCF t (some x) hi) : t.All (fun a=>x<a) :=
  (allTraversePA c (fun a=>x<a) t).mpr (fun a hm=>chainMemGtPA c t.toList hi x ((boundedListPA c t (some x) hi).mp h) a hm)

theorem boundedOfLtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t lo hi) (g:boundedCF (Ordnode.nil:Ordnode α) lo (some x)) (ha:t.All (fun a=>a<x)) : boundedCF t lo (some x) :=
  (boundedListPA c t lo (some x)).mpr (chainOfLtPA c t.toList lo hi x ((boundedListPA c t lo hi).mp h) ((nilPairIffCF lo (some x)).mp g) ((allTraversePA c (fun a=>a<x) t).mp ha))
theorem boundedOfGtPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF t lo hi) (g:boundedCF (Ordnode.nil:Ordnode α) (some x) hi) (ha:t.All (fun a=>x<a)) : boundedCF t (some x) hi :=
  (boundedListPA c t (some x) hi).mpr (chainOfGtPA c t.toList lo hi x ((boundedListPA c t lo hi).mp h) ((nilPairIffCF (some x) hi).mp g) ((allTraversePA c (fun a=>x<a) t).mp ha))

theorem boundedSeparatePA (c:Cert) {α:Type u} [Preorder α] (l r:Ordnode α) (lo hi:Option α) (x:α) (h:boundedCF l lo (some x)) (g:boundedCF r (some x) hi) : l.All (fun a=>r.All (fun b=>a<b)) := by
  apply (allTraversePA c (fun a=>r.All (fun b=>a<b)) l).mpr
  intro a ha
  have ax:=chainMemLtPA c l.toList lo x ((boundedListPA c l lo (some x)).mp h) a ha
  apply (allTraversePA c (fun b=>a<b) r).mpr
  intro b hb
  exact lt_trans ax (chainMemGtPA c r.toList hi x ((boundedListPA c r (some x) hi).mp g) b hb)
end Peanlib.OrdnodeBounded
