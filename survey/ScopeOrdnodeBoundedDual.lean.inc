namespace Peanlib.OrdnodeBounded
open Ordnode Peanlib.OrdnodeTraverse
universe u

set_option backward.isDefEq.respectTransparency false in
theorem boundedDualPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) (h:boundedCF t lo hi) : @boundedCF αᵒᵈ (OrderDual.instPreorder α) (Ordnode.dual t) hi lo := by
  induction t generalizing lo hi with
  | nil=>cases lo <;> cases hi <;> exact h
  | node s l x r ihl ihr=>
    have chain:chainBoundsCF lo (Ordnode.node s l x r).toList hi:=(boundedListPA c _ lo hi).mp h
    rw [toListNodePA c] at chain
    obtain ⟨left,right⟩:=(chainSplitCF lo l.toList x r.toList hi).mp chain
    have hl:boundedCF l lo (some x):=(boundedListPA c l lo (some x)).mpr left
    have hr:boundedCF r (some x) hi:=(boundedListPA c r (some x) hi).mpr right
    exact ⟨ihr (some x) hi hr,ihl lo (some x) hl⟩

theorem dualTwiceCF {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.dual t)=t := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>change Ordnode.node s (Ordnode.dual (Ordnode.dual l)) x (Ordnode.dual (Ordnode.dual r))=Ordnode.node s l x r;rw [ihl,ihr]

set_option backward.isDefEq.respectTransparency false in
theorem boundedDualIffPA (c:Cert) {α:Type u} [Preorder α] (t:Ordnode α) (lo hi:Option α) : boundedCF t lo hi↔@boundedCF αᵒᵈ (OrderDual.instPreorder α) (Ordnode.dual t) hi lo := by
  constructor
  · exact boundedDualPA c t lo hi
  · intro h
    have g:=boundedDualPA (α:=αᵒᵈ) c (Ordnode.dual t) hi lo h
    change boundedCF (Ordnode.dual (Ordnode.dual t)) lo hi at g
    rw [dualTwiceCF] at g;exact g
end Peanlib.OrdnodeBounded
