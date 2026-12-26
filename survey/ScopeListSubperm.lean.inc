namespace Peanlib.ScopeListSum
universe u v
-- The unused elements are a finite remainder; index-derived Sublist witnesses
-- and occurrence cancellation transport them without assuming decidable equality.
theorem subpermRemainderPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} :
    l.Subperm r ↔ ∃ t,(l++t).Perm r := by
  constructor
  · intro h
    obtain ⟨s,p,q⟩:=h
    obtain ⟨t,pt⟩:= (basicEmbedToSubPA shift unshift zero s r (basicSubToEmbedPA shift unshift zero q)).exists_perm_append
    exact ⟨t,((p.symm).append_right t).trans pt.symm⟩
  · intro h
    obtain ⟨t,p⟩:=h
    have q:l.Sublist (l++t):=(List.prefix_append _ _).sublist
    exact (basicEmbedToSubPA shift unshift zero l _ (basicSubToEmbedPA shift unshift zero q)).subperm.trans p.subperm
theorem subpermSwapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List α) :
    l.Subperm r ↔ ∃ s,s.Perm r ∧ l.Sublist s := by
  constructor
  · intro h
    obtain ⟨t,p⟩:=(subpermRemainderPA shift unshift zero).mp h
    exact ⟨_,p,(List.prefix_append _ _).sublist⟩
  · intro h
    obtain ⟨s,p,q⟩:=h
    have ht := (basicEmbedToSubPA shift unshift zero l s (basicSubToEmbedPA shift unshift zero q)).exists_perm_append
    obtain ⟨t,pt⟩:=ht
    exact (subpermRemainderPA shift unshift zero).mpr ⟨t,pt.symm.trans p⟩
theorem subpermSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (leShift:BasicLEShift) (a:α) (l:List α) :
    l.Subperm [a]↔l=[] ∨ l=[a] := by
  constructor
  · intro h
    obtain ⟨t,p,q⟩:=(subpermSwapPA shift unshift zero l [a]).mp h
    have ht:t=[a]:=by
      cases t with
      | nil=>exact False.elim (Nat.noConfusion (permLengthCF p))
      | cons b t=>
        have e:t.length+1=1:=permLengthCF p
        have h0:t=[]:=by
          cases t with
          | nil=>rfl
          | cons x t=>
            exact False.elim (Nat.noConfusion (Nat.succ.inj e))
        subst t
        have hb:=permMemPA shift unshift zero p b (List.Mem.head _)
        have eba: b=a:=(basicSingletonMemPA shift unshift zero b a).mp hb
        subst b
        rfl
    subst t
    exact (basicSubSingletonPA shift unshift zero leShift a l).mp q
  · intro h
    cases h with
    | inl e=>subst l;exact (basicNilSubCF [a]).subperm
    | inr e=>subst l;exact (List.Perm.refl [a]).subperm
theorem subpermConsInvPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (a:α) {l r:List α}
    (h:(a::l).Subperm (a::r)) : l.Subperm r := by
  obtain ⟨t,p⟩:=(subpermRemainderPA shift unshift zero).mp h
  exact (subpermRemainderPA shift unshift zero).mpr ⟨t,permConsInvPA shift unshift zero outside p⟩
theorem subpermConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) {l r:List α}
    (h:l.Subperm r) : (a::l).Subperm (a::r) := by
  obtain ⟨s,p,q⟩:=h
  exact ⟨a::s,p.cons a,basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingKeepPA shift unshift zero a s r (basicSubToEmbedPA shift unshift zero q))⟩
theorem subpermAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r t w:List α}
    (h:l.Subperm r) (g:t.Subperm w) : (l++t).Subperm (r++w) := by
  obtain ⟨s,p,q⟩:=h
  obtain ⟨x,px,qx⟩:=g
  exact ⟨s++x,p.append px,flattenSubAppendCF (basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero q)) qx⟩
theorem subpermMapInversePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (r:List α) :
    ∀ w:List β,w.Sublist (r.map f)→∃ x:List α,x.Sublist r ∧ w=x.map f := by
  induction r with
  | nil=>
    intro w h
    cases h
    exact ⟨[],List.Sublist.slnil,rfl⟩
  | cons a r ih=>
    intro w h
    cases w with
    | nil=>exact ⟨[],basicNilSubCF _,rfl⟩
    | cons b w=>
      change (b::w).Sublist (f a::r.map f) at h
      cases (basicConsSublistIffPA shift unshift zero b (f a) w _).mp h with
      | inl q=>
        obtain ⟨x,hx,e⟩:=ih _ q
        exact ⟨x,List.Sublist.cons a hx,e⟩
      | inr q=>
        obtain ⟨e,q⟩:=q
        obtain ⟨x,hx,ex⟩:=ih _ q
        exact ⟨a::x,List.Sublist.cons_cons a hx,by cases e;cases ex;rfl⟩
theorem subpermMapPermCF {α:Type u} {β:Type v} (f:α→β) {l r:List α} (h:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction h with
  | nil=>exact List.Perm.nil
  | cons a h ih=>exact List.Perm.cons (f a) ih
  | swap a b l=>exact List.Perm.swap (f a) (f b) _
  | trans p q ih ig=>exact ih.trans ig
theorem subpermMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) {l r:List α}
    (h:l.Subperm r) : (l.map f).Subperm (r.map f) := by
  obtain ⟨s,p,q⟩:=h
  exact ⟨s.map f,subpermMapPermCF f p,flattenSubMapCF f (basicEmbedToSubPA shift unshift zero _ _ (basicSubToEmbedPA shift unshift zero q))⟩
theorem subpermMapIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (hf:Function.Injective f) (l r:List α) :
    (l.map f).Subperm (r.map f) ↔ l.Subperm r := by
  constructor
  · intro h
    obtain ⟨w,p,q⟩:=h
    obtain ⟨x,hx,e⟩:=subpermMapInversePA shift unshift zero f r w q
    subst w
    exact ⟨x,(permMapIffPA shift unshift zero x l f hf).mp p,hx⟩
  · exact subpermMapPA shift unshift zero f
theorem subpermNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside)
    (l r:List α) (h:l.Nodup) (g:l⊆r) : l.Subperm r := by
  induction l generalizing r with
  | nil=>exact (basicNilSubCF _).subperm
  | cons a l ih=>
    cases h with
    | cons hn ht=>
      obtain ⟨pre,post,e⟩:=List.append_of_mem (g (List.Mem.head _))
      subst r
      have sub:l⊆pre++post:=by
        intro x hx
        cases (basicAppendMemPA shift unshift zero outside pre (a::post) x).mp (g (List.Mem.tail a hx)) with
        | inl hl=>exact (basicAppendMemPA shift unshift zero outside pre post x).mpr (Or.inl hl)
        | inr hr=>
          cases (basicConsMemPA shift unshift zero x a post).mp hr with
          | inl eq=>subst x;exact False.elim (hn a hx rfl)
          | inr hpost=>exact (basicAppendMemPA shift unshift zero outside pre post x).mpr (Or.inr hpost)
      obtain ⟨t,p⟩:=(subpermRemainderPA shift unshift zero).mp (ih _ ht sub)
      exact (subpermRemainderPA shift unshift zero).mpr ⟨t,(p.cons a).trans List.perm_middle.symm⟩
end Peanlib.ScopeListSum
