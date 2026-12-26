
namespace Peanlib.ScopeListSum
universe u
theorem subFinMonoLeCF {n m:Nat} (f:Fin n→Fin m) (mono:∀ i j,i.val<j.val→(f i).val<(f j).val) (i j:Fin n) :
    (f i).val≤(f j).val↔i.val≤j.val := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun hi=>Nat.not_le_of_gt (mono j i hi) h)
  · intro h
    by_cases e:i.val=j.val
    · have he:i=j:=Fin.eq_of_val_eq e
      subst j
      exact Nat.le_refl _
    · exact Nat.le_of_lt (mono i j (Nat.lt_of_le_of_ne h e))
def subFinOrderEmbCF {n m:Nat} (f:Fin n→Fin m) (mono:∀ i j,i.val<j.val→(f i).val<(f j).val) : Fin n↪o Fin m where
  toFun:=f
  inj':=by
    intro i j e
    apply Fin.eq_of_val_eq
    exact Nat.le_antisymm ((subFinMonoLeCF f mono i j).mp (congrArg Fin.val e ▸ Nat.le_refl _)) ((subFinMonoLeCF f mono j i).mp (congrArg Fin.val e ▸ Nat.le_refl _))
  map_rel_iff':=by intro i j;exact subFinMonoLeCF f mono i j
theorem subFinEmbStrictCF {n m:Nat} (f:Fin n↪o Fin m) (i j:Fin n) (h:i.val<j.val) :
    (f.toEmbedding.toFun i).val<(f.toEmbedding.toFun j).val := by
  apply Nat.lt_of_not_ge
  intro hj
  have rel:=f.map_rel_iff' (a:=j) (b:=i)
  change (f.toEmbedding.toFun j).val≤(f.toEmbedding.toFun i).val↔j.val≤i.val at rel
  exact Nat.not_le_of_gt h (rel.mp hj)
theorem subFinOrdIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) :
    l.Sublist t↔∃ f:Fin l.length↪o Fin t.length,∀ i,l.get i=t.get (f.toEmbedding.toFun i) := by
  constructor
  · intro h
    obtain ⟨f,mono,hread⟩:=basicSubToEmbedPA shift unshift zero h
    exact ⟨subFinOrderEmbCF f mono,hread⟩
  · rintro ⟨f,hread⟩
    exact basicEmbedToSubPA shift unshift zero l t ⟨f.toEmbedding.toFun,subFinEmbStrictCF f,hread⟩
theorem subNatMonoLeCF (f:Nat→Nat) (mono:∀ i j,i<j→f i<f j) (i j:Nat) :
    f i≤f j↔i≤j := by
  constructor
  · intro h;exact Nat.le_of_not_gt (fun hi=>Nat.not_le_of_gt (mono j i hi) h)
  · intro h
    by_cases e:i=j
    · subst j;exact Nat.le_refl _
    · exact Nat.le_of_lt (mono i j (Nat.lt_of_le_of_ne h e))
def subNatOrderEmbCF (f:Nat→Nat) (mono:∀ i j,i<j→f i<f j) : Nat↪o Nat where
  toFun:=f
  inj':=by
    intro i j e
    exact Nat.le_antisymm ((subNatMonoLeCF f mono i j).mp (e ▸ Nat.le_refl _)) ((subNatMonoLeCF f mono j i).mp (e ▸ Nat.le_refl _))
  map_rel_iff':=by intro i j;exact subNatMonoLeCF f mono i j
theorem subNatEmbStrictCF (f:Nat↪o Nat) (i j:Nat) (h:i<j) : f.toEmbedding.toFun i<f.toEmbedding.toFun j := by
  apply Nat.lt_of_not_ge
  intro hj
  have rel:=f.map_rel_iff' (a:=j) (b:=i)
  change f.toEmbedding.toFun j≤f.toEmbedding.toFun i↔j≤i at rel
  exact Nat.not_le_of_gt h (rel.mp hj)
theorem subOptNonePA {α:Type u} (u':BasicLEUnshift) (l:List α) (n:Nat) (h:l.length≤n) : l.rotGetOpt n=none := by
  induction l generalizing n with
  | nil=>rfl
  | cons a l ih=>
    cases n with
    | zero=>nomatch h
    | succ n=>exact ih n ((nLeIff _ _).mp (u' _ _ ((nLeIff _ _).mpr h)))
theorem subFromNatOrdPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (un:BasicLEUnshift)
    (l t:List α) (f:Nat↪o Nat) (hr:∀ i,l.rotGetOpt i=t.rotGetOpt (f.toEmbedding.toFun i)) : l.Sublist t := by
  have hbound:∀ i:Fin l.length,f.toEmbedding.toFun i.val<t.length:=by
    intro i
    by_cases h:f.toEmbedding.toFun i.val<t.length
    · exact h
    · have e:=hr i.val
      rw [rotGetSome l i.val i.isLt,subOptNonePA un t _ (Nat.le_of_not_gt h)] at e
      cases e
  refine basicEmbedToSubPA shift unshift zero l t ⟨fun i=>⟨f.toEmbedding.toFun i.val,hbound i⟩,?_,?_⟩
  · exact fun i j hij=>subNatEmbStrictCF f i.val j.val hij
  · intro i
    have e:=hr i.val
    rw [rotGetSome l i.val i.isLt,rotGetSome t _ (hbound i)] at e
    exact Option.some.inj e
def subExtendMap {n m:Nat} (f:Fin n→Fin m) (i:Nat) : Nat :=
  if h:i<n then (f ⟨i,h⟩).val else i+m
theorem subExtendMonoCF {n m:Nat} (f:Fin n→Fin m) (mono:∀ i j,i.val<j.val→(f i).val<(f j).val) (i j:Nat) (h:i<j) :
    subExtendMap f i<subExtendMap f j := by
  unfold subExtendMap
  by_cases hi:i<n
  · by_cases hj:j<n
    · rw [dif_pos hi,dif_pos hj];exact mono _ _ h
    · rw [dif_pos hi,dif_neg hj]
      exact Nat.lt_of_lt_of_le (f ⟨i,hi⟩).isLt (Nat.le_add_left _ _)
  · have hj:¬j<n:=fun hj=>hi (Nat.lt_trans h hj)
    rw [dif_neg hi,dif_neg hj]
    exact Nat.add_lt_add_right h _
theorem subNatOrdIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (un:BasicLEUnshift) (l t:List α) :
    l.Sublist t↔∃ f:Nat↪o Nat,∀ i,l.rotGetOpt i=t.rotGetOpt (f.toEmbedding.toFun i) := by
  constructor
  · intro h
    obtain ⟨f,mono,hr⟩:=basicSubToEmbedPA shift unshift zero h
    refine ⟨subNatOrderEmbCF (subExtendMap f) (subExtendMonoCF f mono),?_⟩
    intro i
    change l.rotGetOpt i=t.rotGetOpt (subExtendMap f i)
    by_cases hi:i<l.length
    · rw [subExtendMap,dif_pos hi,rotGetSome l i hi,rotGetSome t _ (f ⟨i,hi⟩).isLt]
      exact congrArg some (hr ⟨i,hi⟩)
    · rw [subExtendMap,dif_neg hi,subOptNonePA un l i (Nat.le_of_not_gt hi),subOptNonePA un t _ (Nat.le_add_left _ _)]
  · rintro ⟨f,hr⟩
    exact subFromNatOrdPA shift unshift zero un l t f hr
theorem dupReadPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (x:α) :
    l.Duplicate x↔∃ i j:Fin l.length,∃ _h:i<j,x=l.get i∧x=l.get j := by
  constructor
  · intro h
    induction h with
    | @cons_mem l hm=>
      obtain ⟨i,e⟩:=basicMemGetPA shift zero hm
      exact ⟨basicZeroFinPA zero l.length,basicUpFinPA shift i,(nLtIff _ _).mp (zero i.val),rfl,e.symm⟩
    | @cons_duplicate a l h ih=>
      obtain ⟨i,j,hi,e₁,e₂⟩:=ih
      exact ⟨basicUpFinPA shift i,basicUpFinPA shift j,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi)),e₁,e₂⟩
  · intro h
    induction l with
    | nil=>obtain ⟨i,_,_,_,_⟩:=h;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | cons a l ih=>
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩,h,e₁,e₂⟩:=h
      change i<j at h
      cases i with
      | zero=>
        cases j with
        | zero=>exact False.elim (Nat.lt_irrefl _ h)
        | succ j=>
          change x=a at e₁
          subst a
          have hj':j<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
          exact .cons_mem (e₂.symm ▸ basicGetMemPA unshift l ⟨j,hj'⟩)
      | succ i=>
        cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ h)
        | succ j=>
          have hi':i<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
          have hj':j<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
          exact .cons_duplicate (ih ⟨⟨i,hi'⟩,⟨j,hj'⟩,(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)),e₁,e₂⟩)
end Peanlib.ScopeListSum
