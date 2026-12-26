namespace Peanlib.OrdnodePA
open Peanlib.Compare Ordnode
universe u

theorem balancedSymPA (c:Cert) {l r:Nat} (h:Ordnode.BalancedSz l r) : Ordnode.BalancedSz r l := by
  rcases h with h|⟨h,g⟩
  · exact Or.inl ((sumComm c l r) ▸ h)
  · exact Or.inr ⟨g,h⟩

theorem balancedZeroPA (c:Cert) (l:Nat) : Ordnode.BalancedSz l 0↔l≤1 :=
  ⟨fun h=>h.elim (zeroSmall c l) (fun h=>zeroLarge c l h.1),fun h=>Or.inl (zeroBack c l h)⟩

theorem balancedUpPA (c:Cert) {l r₁ r₂:Nat} (h₁:r₁≤r₂) (h₂:l+r₂≤1∨r₂≤Ordnode.delta*l) (h:Ordnode.BalancedSz l r₁) : Ordnode.BalancedSz l r₂ := by
  rcases h₂ with small|upper
  · exact Or.inl small
  · by_cases small:l+r₂≤1
    · exact Or.inl small
    · have large:1<l+r₂:=Nat.lt_of_not_ge small
      rcases h with hs|⟨hl,hr⟩
      · exact Or.inr ⟨upSmall c l r₁ r₂ h₁ hs large,upper⟩
      · exact Or.inr ⟨upLarge c l r₁ r₂ h₁ hl,upper⟩

theorem balancedDownPA (c:Cert) {l r₁ r₂:Nat} (h₁:r₁≤r₂) (h₂:l+r₂≤1∨l≤Ordnode.delta*r₁) (h:Ordnode.BalancedSz l r₂) : Ordnode.BalancedSz l r₁ := by
  rcases h with small|⟨hl,hr⟩
  · exact Or.inl (downSmall c l r₁ r₂ h₁ small)
  · rcases h₂ with small|lower
    · exact Or.inl (downSmall c l r₁ r₂ h₁ small)
    · exact Or.inr ⟨lower,downLarge c l r₁ r₂ h₁ hr⟩

theorem sizeDualCF {α:Type u} (t:Ordnode α) : (Ordnode.dual t).size=t.size := by cases t <;> rfl

theorem dualTwiceCF {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.dual t)=t := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>change Ordnode.node s (Ordnode.dual (Ordnode.dual l)) x (Ordnode.dual (Ordnode.dual r))=Ordnode.node s l x r;rw [ihl,ihr]

theorem makeSizedPA (c:Cert) {α:Type u} {l r:Ordnode α} {x:α} (hl:l.Sized) (hr:r.Sized) : (Ordnode.node' l x r).Sized :=
  ⟨cacheTransport c (l.size+r.size+1) l.size r.size l.size r.size rfl rfl rfl,hl,hr⟩

theorem sizeRealPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : t.size=t.realSize := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>exact cacheTransport c s l.size r.size l.realSize r.realSize h.1 (ihl h.2.1) (ihr h.2.2)

theorem sizedPosPA (c:Cert) {α:Type u} {s:Nat} {l r:Ordnode α} {x:α} (h:(Ordnode.node s l x r).Sized) : 0<s := h.1.symm ▸ positive c l.size r.size

theorem sizeZeroPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : t.size=0 ↔ t=Ordnode.nil := by
  cases t with
  | nil=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | node s l x r=>
    constructor
    · intro e;have hp:=sizedPosPA c h;change s=0 at e;have hbad:0<0:=e ▸ hp;exact False.elim (Nat.not_lt_zero 0 hbad)
    · intro e;nomatch e

theorem sizedDualPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) : (Ordnode.dual t).Sized := by
  induction t with
  | nil=>exact ⟨⟩
  | node s l x r ihl ihr=>
    refine ⟨?_,ihr h.2.2,ihl h.2.1⟩
    rw [sizeDualCF,sizeDualCF]
    exact h.1.trans (congrArg (·+1) (sumComm c l.size r.size))

theorem sizedDualIffPA (c:Cert) {α:Type u} (t:Ordnode α) : (Ordnode.dual t).Sized ↔ t.Sized :=
  ⟨fun h=>dualTwiceCF t ▸ sizedDualPA c _ h, sizedDualPA c t⟩

theorem balancedDualPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Balanced) : (Ordnode.dual t).Balanced := by
  induction t with
  | nil=>exact ⟨⟩
  | node s l x r ihl ihr=>refine ⟨?_,ihr h.2.2,ihl h.2.1⟩;rw [sizeDualCF,sizeDualCF];exact balancedSymPA c h.1

theorem dualNodePA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node' l x r)=Ordnode.node' (Ordnode.dual r) x (Ordnode.dual l) := by
  change Ordnode.node (l.size+r.size+1) _ _ _=Ordnode.node ((Ordnode.dual r).size+(Ordnode.dual l).size+1) _ _ _
  rw [sizeDualCF,sizeDualCF,sumComm c l.size r.size]

theorem dualNode3LPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node3L l x m y r)=Ordnode.node3R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  unfold Ordnode.node3L Ordnode.node3R;rw [dualNodePA c,dualNodePA c]

theorem dualNode3RPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node3R l x m y r)=Ordnode.node3L (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  unfold Ordnode.node3L Ordnode.node3R;rw [dualNodePA c,dualNodePA c]

theorem dualNode4LPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node4L l x m y r)=Ordnode.node4R (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  cases m with
  | nil=>exact dualNode3LPA c l x Ordnode.nil y r
  | node sz ml z mr=>change Ordnode.dual (Ordnode.node' (Ordnode.node' l x ml) z (Ordnode.node' mr y r))=Ordnode.node' (Ordnode.node' (Ordnode.dual r) y (Ordnode.dual mr)) z (Ordnode.node' (Ordnode.dual ml) x (Ordnode.dual l));rw [dualNodePA c,dualNodePA c,dualNodePA c]

theorem dualNode4RPA (c:Cert) {α:Type u} (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : Ordnode.dual (Ordnode.node4R l x m y r)=Ordnode.node4L (Ordnode.dual r) y (Ordnode.dual m) x (Ordnode.dual l) := by
  cases m with
  | nil=>exact dualNode3RPA c l x Ordnode.nil y r
  | node sz ml z mr=>change Ordnode.dual (Ordnode.node' (Ordnode.node' l x ml) z (Ordnode.node' mr y r))=Ordnode.node' (Ordnode.node' (Ordnode.dual r) y (Ordnode.dual mr)) z (Ordnode.node' (Ordnode.dual ml) x (Ordnode.dual l));rw [dualNodePA c,dualNodePA c,dualNodePA c]

theorem node3LSizePA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} : (Ordnode.node3L l x m y r).size=l.size+m.size+r.size+2 := leftSize c l.size m.size r.size

theorem node3RSizePA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} : (Ordnode.node3R l x m y r).size=l.size+m.size+r.size+2 := rightSize c l.size m.size r.size

theorem node4LSizePA (c:Cert) {α:Type u} {l m r:Ordnode α} {x y:α} (hm:m.Sized) : (Ordnode.node4L l x m y r).size=l.size+m.size+r.size+2 := by
  cases m with
  | nil=>exact node3LSizePA c
  | node sz ml z mr=>exact doubleSize c l.size r.size sz ml.size mr.size hm.1
end Peanlib.OrdnodePA
