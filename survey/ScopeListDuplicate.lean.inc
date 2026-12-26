namespace Peanlib.ScopeListSum
universe u
theorem duplicateToIndexPA {α:Type u} (shift:VecShift) (zero:VecZero) {x:α} {l:List α} (h:List.Duplicate x l) :
    ∃ i j:Fin l.length,i.val<j.val ∧ l.get i=x ∧ l.get j=x := by
  induction h with
  | @cons_mem l h=>
    obtain ⟨j,e⟩:=basicMemGetPA shift zero h
    refine ⟨⟨0,(nLtIff _ _).mp (zero l.length)⟩,⟨j.val+1,(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))⟩,?_,rfl,e⟩
    exact (nLtIff _ _).mp (zero j.val)
  | @cons_duplicate y l h ih=>
    obtain ⟨i,j,hij,e1,e2⟩:=ih
    exact ⟨⟨i.val+1,(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))⟩,⟨j.val+1,(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))⟩,(nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij)),e1,e2⟩
theorem duplicateFromIndexPA {α:Type u} (unshift:VecUnshift) {x:α} (l:List α) (i j:Fin l.length) (h:i.val<j.val) (e1:l.get i=x) (e2:l.get j=x) :
    List.Duplicate x l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>
    obtain ⟨i,hi⟩:=i
    obtain ⟨j,hj⟩:=j
    cases j with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ j=>
      have hj':j<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
      cases i with
      | zero=>
        have e:a=x:=e1
        subst a
        exact List.Duplicate.cons_mem (e2 ▸ basicGetMemPA unshift l ⟨j,hj'⟩)
      | succ i=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
        exact List.Duplicate.cons_duplicate (ih ⟨i,hi'⟩ ⟨j,hj'⟩ ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h))) e1 e2)
theorem duplicateIndexIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (x:α) :
    List.Duplicate x l↔∃ i j:Fin l.length,i.val<j.val∧l.get i=x∧l.get j=x := by
  constructor
  · exact duplicateToIndexPA shift zero
  · rintro ⟨i,j,h,e1,e2⟩;exact duplicateFromIndexPA unshift l i j h e1 e2
theorem duplicateMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l:List α} {x:α} (h:List.Duplicate x l) : x∈l := by
  obtain ⟨i,j,hi,e,ej⟩:=duplicateToIndexPA shift zero h
  exact e ▸ basicGetMemPA unshift l i
theorem duplicateConsMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l:List α} {x:α} (h:x∈l) : List.Duplicate x (x::l) := by
  obtain ⟨i,e⟩:=basicMemGetPA shift zero h
  exact duplicateFromIndexPA unshift (x::l) ⟨0,(nLtIff _ _).mp (zero l.length)⟩ ⟨i.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))⟩ ((nLtIff _ _).mp (zero i.val)) rfl e
theorem duplicateConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l:List α} {x:α} (h:List.Duplicate x l) (y:α) : List.Duplicate x (y::l) := by
  obtain ⟨i,j,hi,e,ej⟩:=duplicateToIndexPA shift zero h
  exact duplicateFromIndexPA unshift (y::l) ⟨i.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))⟩ ⟨j.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr j.isLt))⟩ ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))) e ej
theorem duplicateMemConsSelfPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l:List α} {x:α} (h:List.Duplicate x (x::l)) : x∈l := by
  obtain ⟨i,j,hi,e,ej⟩:=duplicateToIndexPA shift zero h
  obtain ⟨j,hj⟩:=j
  cases j with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ j=>
    have hj':j<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
    exact ej ▸ basicGetMemPA unshift l ⟨j,hj'⟩
theorem duplicateConsIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (x y:α) :
    List.Duplicate x (y::l)↔(y=x ∧ x∈l)∨List.Duplicate x l := by
  constructor
  · intro h
    obtain ⟨i,j,hij,ei,ej⟩:=duplicateToIndexPA shift zero h
    obtain ⟨j,hj⟩:=j
    cases j with
    | zero=>exact False.elim (Nat.not_lt_zero _ hij)
    | succ j=>
      have hj':j<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj))
      obtain ⟨i,hi⟩:=i
      cases i with
      | zero=>exact Or.inl ⟨ei,ej ▸ basicGetMemPA unshift l ⟨j,hj'⟩⟩
      | succ i=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))
        exact Or.inr (duplicateFromIndexPA unshift l ⟨i,hi'⟩ ⟨j,hj'⟩ ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hij))) ei ej)
  · intro h
    cases h with
    | inl h=>obtain ⟨e,hm⟩:=h;exact e.symm ▸ duplicateConsMemPA shift unshift zero hm
    | inr h=>exact duplicateConsPA shift unshift zero h y
theorem duplicateNilFalsePA {α:Type u} (shift:VecShift) (zero:VecZero) (x:α) (h:List.Duplicate x []) : False := by
  obtain ⟨i,_,_,_,_⟩:=duplicateToIndexPA shift zero h
  exact Nat.not_lt_zero _ i.isLt
theorem duplicateSingletonFalsePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (x y:α) (h:List.Duplicate x [y]) : False := by
  obtain ⟨i,j,hij,ei,ej⟩:=duplicateToIndexPA shift zero h
  obtain ⟨j,hj⟩:=j
  cases j with
  | zero=>exact Nat.not_lt_zero _ hij
  | succ j=>exact Nat.not_lt_zero _ ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem duplicateMonoSublistPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} {x:α} (h:List.Duplicate x l) (hs:l.Sublist t) : List.Duplicate x t := by
  obtain ⟨i,j,hij,ei,ej⟩:=duplicateToIndexPA shift zero h
  obtain ⟨f,hf,hr⟩:=basicSubToEmbedPA shift unshift zero hs
  exact duplicateFromIndexPA unshift t (f i) (f j) (hf i j hij) ((hr i).symm.trans ei) ((hr j).symm.trans ej)
theorem duplicateSingletonSubCF {α:Type u} {l:List α} {x:α} (h:x∈l) : [x].Sublist l := by
  induction h with
  | head l=>exact List.Sublist.cons_cons x (basicNilSubCF l)
  | tail a h ih=>exact List.Sublist.cons a ih
theorem duplicateSublistIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (x:α) :
    List.Duplicate x l↔[x,x].Sublist l := by
  constructor
  · intro h
    induction h with
    | cons_mem h=>exact List.Sublist.cons_cons x (duplicateSingletonSubCF h)
    | cons_duplicate h ih=>exact List.Sublist.cons _ ih
  · intro h
    obtain ⟨f,hf,hr⟩:=basicSubToEmbedPA shift unshift zero h
    let i:Fin ([x,x]:List α).length:=⟨0,(nLtIff _ _).mp (zero 1)⟩
    let j:Fin ([x,x]:List α).length:=⟨1,(nLtIff _ _).mp (shift 1 0 (zero 0))⟩
    exact duplicateFromIndexPA unshift l (f i) (f j) (hf i j ((nLtIff _ _).mp (zero 0))) (hr i).symm (hr j).symm
theorem duplicateNodupIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    l.Nodup↔∀ x,¬List.Duplicate x l := by
  constructor
  · intro h x hd
    obtain ⟨i,j,hij,ei,ej⟩:=duplicateToIndexPA shift zero hd
    exact ((sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mp h i j hij) (ei.trans ej.symm)
  · intro h
    apply (sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) l).mpr
    intro i j hij eq
    exact h (l.get j) (duplicateFromIndexPA unshift l i j hij eq rfl)
end Peanlib.ScopeListSum
