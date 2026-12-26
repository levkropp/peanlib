namespace Peanlib.ScopeListSum
universe u
theorem sortHeadRelPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop)
    (a b:α) (l:List α) (hp:List.Pairwise r (a::l)) (hb:b∈l) : r a b := by
  obtain ⟨j,hj,e⟩:=rotMemGet hb
  have h0:0<(a::l).length:=(nLtIff _ _).mp (zero l.length)
  have hj':j+1<(a::l).length:=(nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
  have hrel:=(sortPairIndexPA shift unshift zero r (a::l)).mp hp ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j))
  change r a (l.get ⟨j,hj⟩) at hrel
  exact e ▸ hrel
theorem sortPairTail {α:Type u} {r:α→α→Prop} {a:α} {l:List α} (h:List.Pairwise r (a::l)) : List.Pairwise r l := by cases h with | cons _ h=>exact h
theorem sortHeadEqPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [Std.Antisymm r]
    (a b:α) (l t:List α) (hp:List.Pairwise r (a::l)) (hq:List.Pairwise r (b::t)) (ha:a∈b::t) (hb:b∈a::l) : a=b := by
  cases (sortConsMemIff a b t).mp ha with
  | inl e=>exact e
  | inr ha=>
    cases (sortConsMemIff b a l).mp hb with
    | inl e=>exact e.symm
    | inr hb=>exact antisymm (sortHeadRelPA shift unshift zero r a b l hp hb) (sortHeadRelPA shift unshift zero r b a t hq ha)
inductive SortDelete {α:Type u} (a:α) : List α→List α→Prop where
  | head (l:List α) : SortDelete a (a::l) l
  | tail (b:α) {l r:List α} : SortDelete a l r→SortDelete a (b::l) (b::r)
theorem sortDeletePerm {α:Type u} {a:α} {l r:List α} (h:SortDelete a l r) : List.Perm (a::r) l := by
  induction h with
  | head l=>exact List.Perm.refl _
  | tail b h ih=>exact (List.Perm.swap b a _).trans (List.Perm.cons b ih)
theorem sortDeleteTransport {α:Type u} {a:α} {l t:List α} (h:List.Perm l t) :
    ∀ r,SortDelete a l r→∃ q,SortDelete a t q ∧ List.Perm r q := by
  induction h with
  | nil=>intro r d;cases d
  | cons b h ih=>
    intro r d
    cases d with
    | head l=>exact ⟨_,SortDelete.head _,h⟩
    | tail b d=>
      obtain ⟨q,hq,hp⟩:=ih _ d
      exact ⟨b::q,SortDelete.tail b hq,List.Perm.cons b hp⟩
  | swap b c l=>
    intro r d
    cases d with
    | head=>exact ⟨_,SortDelete.tail _ (SortDelete.head _),List.Perm.refl _⟩
    | tail _ d=>
      cases d with
      | head=>exact ⟨_,SortDelete.head _,List.Perm.refl _⟩
      | tail _ d=>exact ⟨_,SortDelete.tail _ (SortDelete.tail _ d),List.Perm.swap _ _ _⟩
  | trans h₁ h₂ ih₁ ih₂=>
    intro r d
    obtain ⟨q,hq,hp⟩:=ih₁ r d
    obtain ⟨z,hz,hp'⟩:=ih₂ q hq
    exact ⟨z,hz,hp.trans hp'⟩
theorem sortDeleteHeadPerm {α:Type u} {a:α} {t r:List α} (d:SortDelete a (a::t) r) : List.Perm r t := by
  cases d with
  | head t=>exact List.Perm.refl _
  | tail _ d=>exact sortDeletePerm d
theorem sortPermConsInv {α:Type u} {a:α} {l t:List α} (h:List.Perm (a::l) (a::t)) : List.Perm l t := by
  obtain ⟨q,hq,hp⟩:=sortDeleteTransport h l (SortDelete.head l)
  exact hp.trans (sortDeleteHeadPerm hq)
theorem sortPermUniquePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [Std.Antisymm r]
    (l t:List α) (hp:List.Pairwise r l) (hq:List.Pairwise r t) (h:List.Perm l t) : l=t := by
  induction l generalizing t with
  | nil=>cases t with
    | nil=>rfl
    | cons b t=>exact False.elim (nomatch rotPermMem h.symm (List.Mem.head t))
  | cons a l ih=>cases t with
    | nil=>exact False.elim (nomatch rotPermMem h (List.Mem.head l))
    | cons b t=>
      have e:=sortHeadEqPA shift unshift zero r a b l t hp hq (rotPermMem h (List.Mem.head l)) (rotPermMem h.symm (List.Mem.head t))
      subst b
      exact congrArg (List.cons a) (ih t (sortPairTail hp) (sortPairTail hq) (sortPermConsInv h))
theorem sortSubsetUniquePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [Std.Antisymm r] [Std.Irrefl r]
    (l t:List α) (hp:List.Pairwise r l) (hq:List.Pairwise r t) (h:∀ x∈l,x∈t) (hh:∀ x∈t,x∈l) : l=t := by
  induction l generalizing t with
  | nil=>cases t with
    | nil=>rfl
    | cons b t=>exact False.elim (nomatch hh b (List.Mem.head t))
  | cons a l ih=>cases t with
    | nil=>exact False.elim (nomatch h a (List.Mem.head l))
    | cons b t=>
      have e:=sortHeadEqPA shift unshift zero r a b l t hp hq (h a (List.Mem.head l)) (hh b (List.Mem.head t))
      subst b
      have h1:∀ x∈l,x∈t:=by
        intro x hx
        cases (sortConsMemIff x a t).mp (h x (List.Mem.tail _ hx)) with
        | inl e=>subst x;exact False.elim (irrefl a (sortHeadRelPA shift unshift zero r a a l hp hx))
        | inr ht=>exact ht
      have h2:∀ x∈t,x∈l:=by
        intro x hx
        cases (sortConsMemIff x a l).mp (hh x (List.Mem.tail _ hx)) with
        | inl e=>subst x;exact False.elim (irrefl a (sortHeadRelPA shift unshift zero r a a t hq hx))
        | inr hl=>exact hl
      exact congrArg (List.cons a) (ih t (sortPairTail hp) (sortPairTail hq) h1 h2)
theorem sortSublistMem {α:Type u} {l t:List α} (h:List.Sublist l t) {a:α} (ha:a∈l) : a∈t := by
  induction h with
  | slnil=>exact nomatch ha
  | cons b h ih=>exact List.Mem.tail b (ih ha)
  | cons_cons b h ih=>cases ha with
    | head=>exact List.Mem.head _
    | tail _ ha=>exact List.Mem.tail b (ih ha)
theorem sortSublistPairwise {α:Type u} {r:α→α→Prop} {l t:List α} (h:List.Sublist l t) (hp:List.Pairwise r t) : List.Pairwise r l := by
  induction h with
  | slnil=>exact List.Pairwise.nil
  | cons b h ih=>exact ih (sortPairTail hp)
  | cons_cons b h ih=>cases hp with
    | cons hhead htail=>exact List.Pairwise.cons (fun a ha=>hhead a (sortSublistMem h ha)) (ih htail)
theorem sortSubpermUniquePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) [Std.Antisymm r]
    (l t:List α) (h:List.Subperm l t) (hp:List.Pairwise r l) (hq:List.Pairwise r t) : List.Sublist l t := by
  obtain ⟨d,hd,hs⟩:=h
  have e:=sortPermUniquePA shift unshift zero r d l (sortSublistPairwise hs hq) hp hd
  exact e ▸ hs
theorem sortLEStrictNodupPA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α)
    (h:sortLECF l) (hn:l.Nodup) : sortLTCF l := by
  intro i j hij
  have hne: l.get i≠l.get j:=(sortPairIndexPA shift unshift zero (·≠·) l).mp hn i j hij
  exact lt_of_le_of_ne (h i j (Nat.le_of_lt hij)) hne
theorem sortGEStrictNodupPA {α:Type u} [PartialOrder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α)
    (h:sortGECF l) (hn:l.Nodup) : sortGTCF l := by
  intro i j hij
  have hne:l.get i≠l.get j:=(sortPairIndexPA shift unshift zero (·≠·) l).mp hn i j hij
  exact lt_of_le_of_ne (h i j (Nat.le_of_lt hij)) (fun e=>hne e.symm)
theorem sortLTLeIffPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortLTCF l) (i j:Fin l.length) :
    l.get i≤l.get j↔i.val≤j.val := by
  constructor
  · intro hle
    apply Nat.le_of_not_gt
    intro hn
    exact (not_le_of_gt (h j i hn)) hle
  · exact sortLTWeakPA strict l h i j
theorem sortLTltIffPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortLTCF l) (i j:Fin l.length) :
    l.get i<l.get j↔i.val<j.val := by
  constructor
  · intro hl
    have hle: i.val≤j.val:=(sortLTLeIffPA strict l h i j).mp (le_of_lt hl)
    have hne:i.val≠j.val:=fun e=> (lt_irrefl _ (Fin.eq_of_val_eq e ▸ hl))
    exact (nLtIff _ _).mp (strict i.val j.val ((nLeIff _ _).mpr hle) hne)
  · exact h i j
theorem sortGTLeIffPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortGTCF l) (i j:Fin l.length) :
    l.get i≤l.get j↔j.val≤i.val := by
  constructor
  · intro hle
    apply Nat.le_of_not_gt
    intro hn
    exact (not_le_of_gt (h i j hn)) hle
  · exact sortGTWeakPA strict l h j i
theorem sortGTltIffPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortGTCF l) (i j:Fin l.length) :
    l.get i<l.get j↔j.val<i.val := by
  constructor
  · intro hl
    have hle:j.val≤i.val:=(sortGTLeIffPA strict l h i j).mp (le_of_lt hl)
    have hne:j.val≠i.val:=fun e=> (lt_irrefl _ (Fin.eq_of_val_eq e ▸ hl))
    exact (nLtIff _ _).mp (strict j.val i.val ((nLeIff _ _).mpr hle) hne)
  · exact h j i
end Peanlib.ScopeListSum
