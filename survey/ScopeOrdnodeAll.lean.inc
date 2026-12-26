namespace Peanlib.OrdnodeTraverse
open Ordnode Peanlib.ScopeListSum
universe u

theorem allImpPA (c:Cert) {α:Type u} {p q:α→Prop} (H:∀ a,p a→q a) (t:Ordnode α) (h:t.All p) : t.All q :=
  (allTraversePA c q t).mpr (fun a hm=>H a ((allTraversePA c p t).mp h a hm))
theorem anyImpPA (c:Cert) {α:Type u} {p q:α→Prop} (H:∀ a,p a→q a) (t:Ordnode α) (h:t.Any p) : t.Any q := by
  obtain ⟨a,hm,hp⟩:=(anyTraversePA c p t).mp h
  exact (anyTraversePA c q t).mpr ⟨a,hm,H a hp⟩

theorem allSingletonPA (c:Cert) {α:Type u} (p:α→Prop) (x:α) : (Ordnode.singleton x).All p↔p x := by
  have e:(Ordnode.singleton x).toList=[x]:=toListNodePA c 1 Ordnode.nil x Ordnode.nil
  constructor
  · intro h;exact (allTraversePA c p _).mp h x (e.symm ▸ (basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) x x).mpr rfl)
  · intro h;apply (allTraversePA c p _).mpr
    intro a hm;exact ((basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) a x).mp (e ▸ hm)).symm ▸ h

theorem anySingletonPA (c:Cert) {α:Type u} (p:α→Prop) (x:α) : (Ordnode.singleton x).Any p↔p x := by
  have e:(Ordnode.singleton x).toList=[x]:=toListNodePA c 1 Ordnode.nil x Ordnode.nil
  constructor
  · intro h;obtain ⟨a,hm,hp⟩:=(anyTraversePA c p _).mp h
    exact ((basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) a x).mp (e ▸ hm)) ▸ hp
  · intro h;exact (anyTraversePA c p _).mpr ⟨x,e.symm ▸ (basicSingletonMemPA (trShift c) (trUnshift c) (trZero c) x x).mpr rfl,h⟩

theorem dualMemTraversePA (c:Cert) {α:Type u} (t:Ordnode α) (a:α) : a∈(Ordnode.dual t).toList↔a∈t.toList := by
  induction t with
  | nil=>exact Iff.rfl
  | node s l x r ihl ihr=>
    change a∈(Ordnode.node s (Ordnode.dual r) x (Ordnode.dual l)).toList↔a∈(Ordnode.node s l x r).toList
    apply (memNodePA c s (Ordnode.dual r) x (Ordnode.dual l) a).trans
    apply Iff.trans _ (memNodePA c s l x r a).symm
    constructor
    · intro h;rcases h with h|h|h
      · exact Or.inr (Or.inr (ihr.mp h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (ihl.mp h)
    · intro h;rcases h with h|h|h
      · exact Or.inr (Or.inr (ihl.mpr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (ihr.mpr h)

theorem allDualTraversePA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) : (Ordnode.dual t).All p↔t.All p :=
  (allTraversePA c p (Ordnode.dual t)).trans ((show (∀ a,a∈(Ordnode.dual t).toList→p a)↔∀ a,a∈t.toList→p a from
    ⟨fun h a hm=>h a ((dualMemTraversePA c t a).mpr hm),fun h a hm=>h a ((dualMemTraversePA c t a).mp hm)⟩).trans (allTraversePA c p t).symm)

theorem allNodeTraversePA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.node' l x r).All p↔l.All p∧p x∧r.All p := by
  constructor
  · intro h
    have H:∀ a,a∈(Ordnode.node' l x r).toList→p a:=(allTraversePA c p _).mp h
    refine ⟨?_,?_,?_⟩
    · exact (allTraversePA c p l).mpr (fun a hm=>H a ((memNodePA c _ l x r a).mpr (Or.inl hm)))
    · exact H x ((memNodePA c _ l x r x).mpr (Or.inr (Or.inl rfl)))
    · exact (allTraversePA c p r).mpr (fun a hm=>H a ((memNodePA c _ l x r a).mpr (Or.inr (Or.inr hm))))
  · rintro ⟨hl,hx,hr⟩
    apply (allTraversePA c p _).mpr
    intro a hm
    rcases (memNodePA c _ l x r a).mp hm with hm|e|hm
    · exact (allTraversePA c p l).mp hl a hm
    · exact e.symm ▸ hx
    · exact (allTraversePA c p r).mp hr a hm

theorem allNode3LPA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node3L l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  apply (allNodeTraversePA c p (Ordnode.node' l x m) y r).trans
  constructor
  · intro h;have g:=(allNodeTraversePA c p l x m).mp h.1
    exact ⟨g.1,g.2.1,g.2.2,h.2.1,h.2.2⟩
  · intro h;exact ⟨(allNodeTraversePA c p l x m).mpr ⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem allNode3RPA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node3R l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  apply (allNodeTraversePA c p l x (Ordnode.node' m y r)).trans
  exact ⟨fun h=>⟨h.1,h.2.1,(allNodeTraversePA c p m y r).mp h.2.2⟩,fun h=>⟨h.1,h.2.1,(allNodeTraversePA c p m y r).mpr h.2.2⟩⟩

theorem allNode4LPA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node4L l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  cases m with
  | nil=>exact allNode3LPA c p l x Ordnode.nil y r
  | node s ml z mr=>
    change (Ordnode.node' (Ordnode.node' l x ml) z (Ordnode.node' mr y r)).All p↔l.All p∧p x∧(Ordnode.node s ml z mr).All p∧p y∧r.All p
    apply (allNodeTraversePA c p (Ordnode.node' l x ml) z (Ordnode.node' mr y r)).trans
    constructor
    · intro h
      have q:=(allNodeTraversePA c p l x ml).mp h.1
      have w:=(allNodeTraversePA c p mr y r).mp h.2.2
      exact ⟨q.1,q.2.1,⟨q.2.2,h.2.1,w.1⟩,w.2⟩
    · intro h
      exact ⟨(allNodeTraversePA c p l x ml).mpr ⟨h.1,h.2.1,h.2.2.1.1⟩,h.2.2.1.2.1,(allNodeTraversePA c p mr y r).mpr ⟨h.2.2.1.2.2,h.2.2.2⟩⟩

theorem allNode4RPA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (m:Ordnode α) (y:α) (r:Ordnode α) : (Ordnode.node4R l x m y r).All p↔l.All p∧p x∧m.All p∧p y∧r.All p := by
  cases m with
  | nil=>exact allNode3RPA c p l x Ordnode.nil y r
  | node s ml z mr=>exact allNode4LPA c p l x (Ordnode.node s ml z mr) y r

theorem allRotateLPA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.rotateL l x r).All p↔l.All p∧p x∧r.All p := by
  cases r with
  | nil=>exact allNodeTraversePA c p l x Ordnode.nil
  | node s m y r=>
    change (if m.size<Ordnode.ratio*r.size then Ordnode.node3L l x m y r else Ordnode.node4L l x m y r).All p↔l.All p∧p x∧(Ordnode.node s m y r).All p
    split_ifs
    · exact allNode3LPA c p l x m y r
    · exact allNode4LPA c p l x m y r

theorem allRotateRPA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.rotateR l x r).All p↔l.All p∧p x∧r.All p := by
  cases l with
  | nil=>exact allNodeTraversePA c p Ordnode.nil x r
  | node s l y m=>
    change (if m.size<Ordnode.ratio*l.size then Ordnode.node3R l y m x r else Ordnode.node4R l y m x r).All p↔(Ordnode.node s l y m).All p∧p x∧r.All p
    split_ifs
    · exact (allNode3RPA c p l y m x r).trans ⟨fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩
    · exact (allNode4RPA c p l y m x r).trans ⟨fun h=>⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩

theorem allBalanceTraversePA (c:Cert) {α:Type u} (p:α→Prop) (l:Ordnode α) (x:α) (r:Ordnode α) : (Ordnode.balance' l x r).All p↔l.All p∧p x∧r.All p := by
  unfold Ordnode.balance';split_ifs
  · exact allNodeTraversePA c p l x r
  · exact allRotateLPA c p l x r
  · exact allRotateRPA c p l x r
  · exact allNodeTraversePA c p l x r
end Peanlib.OrdnodeTraverse
