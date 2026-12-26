namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v
theorem permNodupMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (hf:Function.Injective f) (l:List α) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    cases h with
    | cons hn hl=>
      apply List.Pairwise.cons
      · intro b hb e
        obtain ⟨x,hx,he⟩:=(basicMapMemPA shift unshift zero f l b).mp hb
        exact hn x hx (hf (e.trans he.symm))
      · exact ih hl
theorem permNodupOfMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) (h:(l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    change (f a::l.map f).Nodup at h
    cases h with
    | cons hn hl=>
      apply List.Pairwise.cons
      · intro x hx e
        subst x
        exact hn _ ((basicMapMemPA shift unshift zero f l (f a)).mpr ⟨a,hx,rfl⟩) rfl
      · exact ih hl
theorem permAuxPrimeNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:List α) (x:α) (hx:x∉s) :
    (List.permutations'Aux x s).Nodup := by
  induction s with
  | nil=>exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
  | cons a s ih=>
    apply List.Pairwise.cons
    · intro q h e
      obtain ⟨w,hw,he⟩:=(basicMapMemPA shift unshift zero (List.cons a) _ q).mp h
      exact hx ((List.cons.inj (he.trans e.symm)).1 ▸ List.Mem.head _)
    · exact permNodupMapPA shift unshift zero (List.cons a) (fun _ _ e=>(List.cons.inj e).2) _ (ih (fun h=>hx (List.Mem.tail _ h)))
theorem permAuxPrimeNonmemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:List α) (x:α) (h:(List.permutations'Aux x s).Nodup) :
    x∉s := by
  induction s with
  | nil=>intro hm;nomatch hm
  | cons a s ih=>
    intro hm
    change ((x::a::s)::(List.permutations'Aux x s).map (List.cons a)).Nodup at h
    cases h with
    | cons hn hl=>
      cases (basicConsMemPA shift unshift zero x a s).mp hm with
      | inl e=>
        subst a
        have hm:x::s∈List.permutations'Aux x s := by cases s with | nil=>exact List.Mem.head _ | cons a s=>exact List.Mem.head _
        exact hn _ ((basicMapMemPA shift unshift zero (List.cons x) _ _).mpr ⟨x::s,hm,rfl⟩) rfl
      | inr hm=>exact ih (permNodupOfMapPA shift unshift zero _ _ hl) hm
theorem permAuxHeadMemCF {α:Type u} (x:α) (s:List α) : x::s∈List.permutations'Aux x s := by
  cases s with | nil=>exact List.Mem.head _ | cons a s=>exact List.Mem.head _
theorem permAuxDisjointPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (x:α) (l r q:List α)
    (hl:x∉l) (hr:x∉r) (h:q∈List.permutations'Aux x l) (h':q∈List.permutations'Aux x r) : l=r := by
  induction l generalizing r q with
  | nil=>
    have e:q=[x]:=(basicSingletonMemPA shift unshift zero q [x]).mp h
    subst q
    cases r with
    | nil=>rfl
    | cons b r=>
      cases (basicConsMemPA shift unshift zero [x] (x::b::r) _).mp h' with
      | inl e=>nomatch List.cons.inj e |>.2
      | inr h'=>
        obtain ⟨w,hw,he⟩:=(basicMapMemPA shift unshift zero (List.cons b) _ [x]).mp h'
        exact False.elim (hr ((List.cons.inj he).1 ▸ List.Mem.head _))
  | cons a l ih=>
    cases r with
    | nil=>
      have e:q=[x]:=(basicSingletonMemPA shift unshift zero q [x]).mp h'
      subst q
      cases (basicConsMemPA shift unshift zero [x] (x::a::l) _).mp h with
      | inl e=>nomatch List.cons.inj e |>.2
      | inr h=>
        obtain ⟨w,hw,he⟩:=(basicMapMemPA shift unshift zero (List.cons a) _ [x]).mp h
        exact False.elim (hl ((List.cons.inj he).1 ▸ List.Mem.head _))
    | cons b r=>
      cases (basicConsMemPA shift unshift zero q (x::a::l) _).mp h with
      | inl e=>
        subst q
        cases (basicConsMemPA shift unshift zero (x::a::l) (x::b::r) _).mp h' with
        | inl e=>exact (List.cons.inj e).2
        | inr h'=>
          obtain ⟨w,hw,he⟩:=(basicMapMemPA shift unshift zero (List.cons b) _ _).mp h'
          exact False.elim (hr ((List.cons.inj he).1 ▸ List.Mem.head _))
      | inr h=>
        obtain ⟨w,hw,he⟩:=(basicMapMemPA shift unshift zero (List.cons a) _ q).mp h
        subst q
        cases (basicConsMemPA shift unshift zero (a::w) (x::b::r) _).mp h' with
        | inl e=>exact False.elim (hl ((List.cons.inj e).1 ▸ List.Mem.head _))
        | inr h'=>
          obtain ⟨z,hz,e⟩:=(basicMapMemPA shift unshift zero (List.cons b) _ _).mp h'
          obtain ⟨e1,e2⟩:=List.cons.inj e
          subst b
          subst z
          exact congrArg (List.cons a) (ih r w (fun h=>hl (List.Mem.tail _ h)) (fun h=>hr (List.Mem.tail _ h)) hw hz)
theorem permNodupConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l r:List α) (hl:l.Nodup) (hr:r.Nodup)
    (h:∀ x∈l,x∉r) : (l++r).Nodup := by
  induction l with
  | nil=>exact hr
  | cons a l ih=>
    cases hl with
    | cons hn hs=>
      apply List.Pairwise.cons
      · intro x hx e
        subst x
        cases (basicAppendMemPA shift unshift zero outside l r a).mp hx with
        | inl hm=>exact hn _ hm rfl
        | inr hm=>exact h _ (List.Mem.head _) hm
      · exact ih hs (fun x hx=>h x (List.Mem.tail _ hx))
theorem permNodupFlatPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (f:α→List β) (l:List α) (hl:l.Nodup)
    (h:∀ a∈l,(f a).Nodup) (hd:∀ a∈l,∀ b∈l,a≠b→∀ q∈f a,q∉f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    cases hl with
    | cons hn hs=>
      change (f a++l.flatMap f).Nodup
      apply permNodupConcatPA shift unshift zero outside _ _ (h _ (List.Mem.head _))
      · exact ih hs (fun x hx=>h x (List.Mem.tail _ hx)) (fun x hx y hy=>hd x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))
      · intro q hq htail
        obtain ⟨b,hb,hq2⟩:=(permFlatMemPA shift unshift zero outside f l q).mp htail
        exact hd a (List.Mem.head _) b (List.Mem.tail _ hb) (hn _ hb) q hq hq2
theorem permNodupTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} (p:l.Perm r) (h:l.Nodup) : r.Nodup := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    cases h with
    | cons hn hs=>exact List.Pairwise.cons (fun b hb=>hn b (permMemPA shift unshift zero p.symm b hb)) (ih hs)
  | swap a b l=>
    cases h with
    | cons hn hs=>
      cases hs with
      | cons hn2 hs2=>
        apply List.Pairwise.cons
        · intro x hx e
          cases (basicConsMemPA shift unshift zero x b l).mp hx with
          | inl he=>exact hn a (List.Mem.head _) (he.symm.trans e.symm)
          | inr hm=>exact hn2 x hm e
        · exact List.Pairwise.cons (fun x hx=>hn x (List.Mem.tail _ hx)) hs2
  | trans p q ih1 ih2=>exact ih2 (ih1 h)
theorem permPrimeNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s:List α) (hs:s.Nodup) : s.permutations'.Nodup := by
  induction s with
  | nil=>exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
  | cons a s ih=>
    cases hs with
    | cons hn hs=>
      change (s.permutations'.flatMap (List.permutations'Aux a)).Nodup
      apply permNodupFlatPA shift unshift zero outside _ _ (ih hs)
      · intro l hl
        exact permAuxPrimeNodupPA shift unshift zero l a (fun hm=>hn a (permMemPA shift unshift zero ((permPrimeMemIffPA shift unshift zero outside l s).mp hl) a hm) rfl)
      · intro l hl r hr ne q hq hq2
        exact ne (permAuxDisjointPA shift unshift zero a l r q
          (fun hm=>hn a (permMemPA shift unshift zero ((permPrimeMemIffPA shift unshift zero outside l s).mp hl) a hm) rfl)
          (fun hm=>hn a (permMemPA shift unshift zero ((permPrimeMemIffPA shift unshift zero outside r s).mp hr) a hm) rfl) hq hq2)
theorem permEffNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s:List α) (hs:s.Nodup) : (permCF s).Nodup :=
  permNodupTransportPA shift unshift zero (permEquivalentPA shift unshift zero s).symm (permPrimeNodupPA shift unshift zero outside s hs)
theorem permNodupAppendSplitPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (l r:List α) (h:(l++r).Nodup) :
    l.Nodup ∧ r.Nodup ∧ ∀ a∈l,a∉r := by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,h,fun _ h=>(nomatch h)⟩
  | cons a l ih=>
    change (a::(l++r)).Nodup at h
    cases h with
    | cons hn hs=>
      obtain ⟨hl,hr,hd⟩:=ih hs
      refine ⟨List.Pairwise.cons (fun b hb=>hn b ((basicAppendMemPA shift unshift zero outside l r b).mpr (Or.inl hb))) hl,hr,?_⟩
      intro b hb hm
      cases (basicConsMemPA shift unshift zero b a l).mp hb with
      | inl eq=>subst b;exact hn a ((basicAppendMemPA shift unshift zero outside l r a).mpr (Or.inr hm)) rfl
      | inr hb=>exact hd b hb hm
theorem permNodupFlatBlockPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (f:α→List β) (l:List α) (h:(l.flatMap f).Nodup) :
    ∀ a∈l,(f a).Nodup := by
  induction l with
  | nil=>intro a hm;nomatch hm
  | cons a l ih=>
    have hs:=permNodupAppendSplitPA shift unshift zero outside (f a) (l.flatMap f) h
    intro x hx
    cases (basicConsMemPA shift unshift zero x a l).mp hx with
    | inl eq=>exact eq.symm ▸ hs.1
    | inr hx=>exact ih hs.2.1 x hx
theorem permNodupFlatInputPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (f:α→List β) (l:List α) (h:(l.flatMap f).Nodup)
    (hne:∀ a∈l,∃ q,q∈f a) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    have hs:=permNodupAppendSplitPA shift unshift zero outside (f a) (l.flatMap f) h
    apply List.Pairwise.cons
    · intro b hb e
      subst b
      obtain ⟨q,hq⟩:=hne a (List.Mem.head _)
      exact hs.2.2 q hq ((permFlatMemPA shift unshift zero outside f l q).mpr ⟨a,hb,hq⟩)
    · exact ih hs.2.1 (fun b hb=>hne b (List.Mem.tail _ hb))
theorem permPrimeNodupReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s:List α) (h:s.permutations'.Nodup) : s.Nodup := by
  induction s with
  | nil=>exact List.Pairwise.nil
  | cons a s ih=>
    change (s.permutations'.flatMap (List.permutations'Aux a)).Nodup at h
    apply List.Pairwise.cons
    · intro b hb e
      subst b
      have hm:s∈s.permutations':=(permPrimeMemIffPA shift unshift zero outside s s).mpr (List.Perm.refl _)
      exact permAuxPrimeNonmemPA shift unshift zero s a (permNodupFlatBlockPA shift unshift zero outside _ _ h s hm) hb
    · exact ih (permNodupFlatInputPA shift unshift zero outside _ _ h (fun l _=>⟨a::l,permAuxHeadMemCF a l⟩))
theorem permEffNodupIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (s:List α) :
    (permCF s).Nodup ↔ s.Nodup := ⟨fun h=>permPrimeNodupReversePA shift unshift zero outside s (permNodupTransportPA shift unshift zero (permEquivalentPA shift unshift zero s) h),permEffNodupPA shift unshift zero outside s⟩
theorem permTakeTwoPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (x y:α) (s:List α) :
    (permCF (x::y::s)).take 2=[x::y::s,y::x::s] := by
  have en:permCF ([]:List α)=[[]]:=congrArg (List.cons []) (auxNil [])
  have eo:permCF [x]=[[x]]:=by
    unfold permCF
    rw [auxCons,auxNil,en]
    rfl
  unfold permCF
  rw [auxCons,en]
  change ((x::y::s)::permAuxCF (y::s) [x]).take 2=_
  rw [auxCons,eo]
  change ((x::y::s)::(List.permutationsAux2 y s (permAuxCF s [y,x]) [x] id).2).take 2=_
  rw [permAuxSecondConsPA shift unshift zero]
  rfl
theorem permFlatLengthCF {α:Type u} {β:Type v} (f:α→List β) (l:List α) :
    (l.flatMap f).length=(l.map (fun x=>(f x).length)).foldr Nat.add 0 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (f a++l.flatMap f).length=(f a).length+(l.map (fun x=>(f x).length)).foldr Nat.add 0;rw [rotAppendLen,ih]
theorem permAuxFoldLengthPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (t:α) (ts:List α) (r L:List (List α)) :
    (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r).length=(L.map List.length).foldr Nat.add 0+r.length := by
  rw [permAuxFoldPA shift unshift zero,rotAppendLen,permFlatLengthCF]
  have e:(L.map (fun x=>(List.permutationsAux2 t ts [] x id).2.length))=L.map List.length := by
    apply basicMapCongrPA shift unshift zero
    intro x _
    exact permAuxSecondLenCF t ts x [] id
  rw [e]
end Peanlib.ScopeListSum
