namespace Peanlib.ScopeListSum
universe u v
theorem nodupAppendMemCF {α:Type u} (a:α) (l t:List α) : a∈l++t ↔ a∈l ∨ a∈t := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun hn=>False.elim (nomatch hn)) id⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>cases ih.mp h with
        | inl h=>exact Or.inl (List.Mem.tail b h)
        | inr h=>exact Or.inr h
    · intro h
      cases h with
      | inl h=>cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail b (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail b (ih.mpr (Or.inr h))
theorem nodupAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    (l++t).Nodup ↔ l.Nodup ∧ t.Nodup ∧ List.Disjoint l t := by
  induction l with
  | nil=>exact ⟨fun h=>⟨List.Pairwise.nil,h,fun _ h _=>nomatch h⟩,fun h=>h.2.1⟩
  | cons a l ih=>
    constructor
    · intro h
      obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a (l++t)).mp h
      obtain ⟨hl,ht,hd⟩:=ih.mp hn
      refine ⟨(nodupConsPA shift unshift zero a l).mpr ⟨fun h=>na ((nodupAppendMemCF a l t).mpr (Or.inl h)),hl⟩,ht,?_⟩
      intro x hx ht'
      cases hx with
      | head=>exact na ((nodupAppendMemCF a l t).mpr (Or.inr ht'))
      | tail _ hl'=>exact hd hl' ht'
    · intro h
      obtain ⟨na,hl⟩ := (nodupConsPA shift unshift zero a l).mp h.1
      have d:List.Disjoint l t:=fun _ ha hb=>h.2.2 (List.Mem.tail a ha) hb
      have hh:=ih.mpr ⟨hl,h.2.1,d⟩
      apply (nodupConsPA shift unshift zero a (l++t)).mpr
      refine ⟨?_,hh⟩
      intro hx
      cases (nodupAppendMemCF a l t).mp hx with
      | inl hx=>exact na hx
      | inr hx=>exact h.2.2 (List.Mem.head _) hx
theorem nodupAppendCommPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    (l++t).Nodup ↔ (t++l).Nodup := by
  constructor
  · intro h
    obtain ⟨hl,ht,hd⟩:=(nodupAppendPA shift unshift zero l t).mp h
    exact (nodupAppendPA shift unshift zero t l).mpr ⟨ht,hl,fun _ ht hl=>hd hl ht⟩
  · intro h
    obtain ⟨ht,hl,hd⟩:=(nodupAppendPA shift unshift zero t l).mp h
    exact (nodupAppendPA shift unshift zero l t).mpr ⟨hl,ht,fun _ hl ht=>hd ht hl⟩
theorem nodupMiddlePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l t:List α) :
    (l++a::t).Nodup ↔ (a::(l++t)).Nodup := by
  constructor
  · intro h
    obtain ⟨hl,hat,hd⟩ := (nodupAppendPA shift unshift zero l (a::t)).mp h
    obtain ⟨na,ht⟩ := (nodupConsPA shift unshift zero a t).mp hat
    apply (nodupConsPA shift unshift zero a (l++t)).mpr
    refine ⟨?_,(nodupAppendPA shift unshift zero l t).mpr ⟨hl,ht,fun x hl ht=>hd hl (List.Mem.tail a ht)⟩⟩
    intro h
    cases (nodupAppendMemCF a l t).mp h with
    | inl h=>exact hd h (List.Mem.head _)
    | inr h=>exact na h
  · intro h
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a (l++t)).mp h
    obtain ⟨hl,ht,hd⟩ := (nodupAppendPA shift unshift zero l t).mp hn
    apply (nodupAppendPA shift unshift zero l (a::t)).mpr
    refine ⟨hl,(nodupConsPA shift unshift zero a t).mpr ⟨fun h=>na ((nodupAppendMemCF a l t).mpr (Or.inr h)),ht⟩,?_⟩
    intro x hl hx
    cases hx with
    | head=>exact na ((nodupAppendMemCF a l t).mpr (Or.inl hl))
    | tail _ ht=>exact hd hl ht
theorem nodupMapMemToCF {α:Type u} {β:Type v} (f:α→β) {a:α} {l:List α} (h:a∈l) : f a∈l.map f := by
  induction h with
  | head=>exact List.Mem.head _
  | tail b h ih=>exact List.Mem.tail _ ih
theorem nodupMapMemFromCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a, a∈l ∧ f a=b := by
  induction l with
  | nil=>exact nomatch h
  | cons a l ih=>cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h=>obtain ⟨x,hx,e⟩:=ih h;exact ⟨x,List.Mem.tail _ hx,e⟩
theorem nodupMapOfPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) (h:(l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero (f a) (l.map f)).mp h
    exact (nodupConsPA shift unshift zero a l).mpr ⟨fun ha=>na (nodupMapMemToCF f ha),ih hn⟩
theorem nodupMapOnPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α)
    (inj:∀ x∈l,∀ y∈l,f x=f y→x=y) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a l).mp h
    apply (nodupConsPA shift unshift zero (f a) (l.map f)).mpr
    refine ⟨?_,ih (fun x hx y hy e=>inj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) e) hn⟩
    intro h
    obtain ⟨x,hx,e⟩:=nodupMapMemFromCF f l _ h
    have ex:=inj x (List.Mem.tail _ hx) a (List.Mem.head _) e
    exact na (ex ▸ hx)
theorem nodupMapInjPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α)
    (h:(l.map f).Nodup) : ∀ x∈l,∀ y∈l,f x=f y→x=y := by
  induction l with
  | nil=>intro x hx;exact nomatch hx
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero (f a) (l.map f)).mp h
    intro x hx y hy e
    cases hx with
    | head=>cases hy with
      | head=>rfl
      | tail _ hy=>exact False.elim (na (e.symm ▸ nodupMapMemToCF f hy))
    | tail _ hx=>cases hy with
      | head=>exact False.elim (na (e ▸ nodupMapMemToCF f hx))
      | tail _ hy=>exact ih hn _ hx _ hy e
theorem nodupFilterMemCF {α:Type u} (p:α→Bool) (l:List α) (x:α) (h:x∈l.filter p) : x∈l := by
  induction l with
  | nil=>exact nomatch h
  | cons b l ih=>
    change x∈(bif p b then b::l.filter p else l.filter p) at h
    cases hb:p b with
    | false=>
      rw [hb] at h
      exact List.Mem.tail _ (ih h)
    | true=>
      rw [hb] at h
      change x∈b::l.filter p at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail _ (ih h)
theorem nodupFilterPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Bool) (l:List α) (h:l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    obtain ⟨na,hn⟩ := (nodupConsPA shift unshift zero a l).mp h
    change (bif p a then a::l.filter p else l.filter p).Nodup
    cases ha:p a with
    | false=>exact ih hn
    | true=>exact (nodupConsPA shift unshift zero a (l.filter p)).mpr ⟨fun h=>na (nodupFilterMemCF p l a h),ih hn⟩
end Peanlib.ScopeListSum
