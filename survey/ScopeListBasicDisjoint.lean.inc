namespace Peanlib.ScopeListSum
universe u v
theorem basicDisjointMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (s t:List α) (inj:Function.Injective f) (h:s.Disjoint t) : (s.map f).Disjoint (t.map f) := by
  intro a hs ht
  obtain ⟨b,hb,eb⟩:=(basicMapMemPA shift unshift zero f s a).mp hs
  obtain ⟨c,hc,ec⟩:=(basicMapMemPA shift unshift zero f t a).mp ht
  exact h hb ((inj (eb.trans ec.symm)).symm ▸ hc)
theorem basicDisjointOfMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (s t:List α) (h:(s.map f).Disjoint (t.map f)) : s.Disjoint t := by
  intro a hs ht
  exact h ((basicMapMemPA shift unshift zero f s (f a)).mpr ⟨a,hs,rfl⟩) ((basicMapMemPA shift unshift zero f t (f a)).mpr ⟨a,ht,rfl⟩)
theorem basicPmapOriginPA {α:Type u} {β:Type v} {P:α→Prop} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:∀ a,P a→β) (l:List α) (H:∀ a,a∈l→P a) (b:β) (h:b∈l.pmap f H) : ∃ a,∃ ha:a∈l,f a (H a ha)=b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>
    change b∈f a (H a (List.Mem.head _))::l.pmap f (fun a h=>H a (List.Mem.tail _ h)) at h
    cases (basicConsMemPA shift unshift zero b _ _).mp h with
    | inl e=>exact ⟨a,(basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl),e.symm⟩
    | inr h=>
      obtain ⟨x,hx,e⟩:=ih _ h
      exact ⟨x,(basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx),e⟩
theorem basicDisjointPmapPA {α:Type u} {β:Type v} {P:α→Prop} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:∀ a,P a→β) (s t:List α)
    (hs:∀ a,a∈s→P a) (ht:∀ a,a∈t→P a) (inj:∀ a b ha hb,f a ha=f b hb→a=b) (h:s.Disjoint t) : (s.pmap f hs).Disjoint (t.pmap f ht) := by
  intro a hx hy
  obtain ⟨b,hb,e⟩:=basicPmapOriginPA shift unshift zero f s hs a hx
  obtain ⟨c,hc,g⟩:=basicPmapOriginPA shift unshift zero f t ht a hy
  exact h hb ((inj b c _ _ (e.trans g.symm)).symm ▸ hc)
theorem basicPermMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {s t:List α} (h:s.Perm t) {a:α} (ha:a∈s) : a∈t := by
  induction h with
  | nil=>exact nomatch ha
  | @cons b s t h ih=>
    apply (basicConsMemPA shift unshift zero a b t).mpr
    cases (basicConsMemPA shift unshift zero a b s).mp ha with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr (ih h)
  | swap x y l=>
    apply (basicConsMemPA shift unshift zero a x (y::l)).mpr
    cases (basicConsMemPA shift unshift zero a y (x::l)).mp ha with
    | inl h=>exact Or.inr ((basicConsMemPA shift unshift zero a y l).mpr (Or.inl h))
    | inr h=>cases (basicConsMemPA shift unshift zero a x l).mp h with
      | inl h=>exact Or.inl h
      | inr h=>exact Or.inr ((basicConsMemPA shift unshift zero a y l).mpr (Or.inr h))
  | trans _ _ ih1 ih2=>exact ih2 (ih1 ha)
theorem basicDisjointPermLeftPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s t l:List α) (h:s.Perm t) : s.Disjoint l↔t.Disjoint l := by
  exact ⟨fun d _ ht hl=>d (basicPermMemPA shift unshift zero h.symm ht) hl,fun d _ hs hl=>d (basicPermMemPA shift unshift zero h hs) hl⟩
theorem basicDisjointPermRightPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s t l:List α) (h:s.Perm t) : l.Disjoint s↔l.Disjoint t := by
  exact ⟨fun d _ hl ht=>d hl (basicPermMemPA shift unshift zero h.symm ht),fun d _ hl hs=>d hl (basicPermMemPA shift unshift zero h hs)⟩
theorem basicInfixFlatMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→List α) (l:List α) (a:α) (h:a∈l) : (f a).IsInfix (l.flatMap f) := by
  induction l with
  | nil=>exact nomatch h
  | cons b l ih=>
    cases (basicConsMemPA shift unshift zero a b l).mp h with
    | inl e=>cases e;exact ⟨[],l.flatMap f,rfl⟩
    | inr h=>
      obtain ⟨s,t,e⟩:=ih h
      refine ⟨f b++s,t,?_⟩
      change ((f b++s)++f a)++t=f b++l.flatMap f
      rw [rotAppendAssoc (f b) s (f a),rotAppendAssoc (f b) (s++f a) t,e]
theorem basicLookupGraphPA {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (a:α) (l:List α) (h:a∈l) : List.lookup a (l.map (fun x=>(x,f x)))=some (f a) := by
  induction l with
  | nil=>exact nomatch h
  | cons b l ih=>
    change (match a==b with | true=>some (f b) | false=>List.lookup a (l.map (fun x=>(x,f x))))=some (f a)
    cases e:a==b with
    | true=>exact congrArg (fun a=>some (f a)) (eq_of_beq e).symm
    | false=>
      apply ih
      cases (basicConsMemPA shift unshift zero a b l).mp h with
      | inl he=>cases he;exact False.elim (Bool.noConfusion (e.symm.trans (beq_self_eq_true _)))
      | inr h=>exact h
end Peanlib.ScopeListSum
