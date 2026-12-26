namespace Peanlib.ScopeListSum
universe u v
theorem basicElemConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : List.elem a (b::l)=((a==b)||List.elem a l) := by
  change (match a==b with | true=>true | false=>List.elem a l)=_
  cases h:a==b <;> rfl
theorem basicElemIffCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : List.elem a l=true ↔ a∈l := by
  induction l with
  | nil=>exact ⟨fun h=>Bool.noConfusion h,fun h=>nomatch h⟩
  | cons b l ih=>
    rw [basicElemConsCF]
    cases e:a==b with
    | true=>exact ⟨fun _=>(eq_of_beq e).symm ▸ List.Mem.head l,fun _=>rfl⟩
    | false=>
      constructor
      · intro h;exact List.Mem.tail _ (ih.mp h)
      · intro h
        cases h with
        | head=>exact False.elim (Bool.noConfusion (e.symm.trans (beq_self_eq_true a)))
        | tail _ h=>exact ih.mpr h
theorem basicFindShiftCF {α:Type u} (p:α→Bool) (l:List α) (k:Nat) : List.findIdx.go p l (k+1)=List.findIdx.go p l k+1 := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then k+1 else List.findIdx.go p l (k+1+1))=(bif p a then k else List.findIdx.go p l (k+1))+1
    cases e:p a with
    | true=>rfl
    | false=>exact ih (k+1)
theorem basicIdxConsCF {α:Type u} [BEq α] (a b:α) (l:List α) : List.idxOf a (b::l)=(bif b==a then 0 else List.idxOf a l+1) := by
  change (bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 1)=(bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 0+1)
  cases e:b==a with
  | true=>rfl
  | false=>exact basicFindShiftCF _ _ 0
theorem basicIdxAtEqCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.length) (hj:j<l.length) (h:i=j) : l.get ⟨i,hi⟩=l.get ⟨j,hj⟩ := by cases h;rfl
theorem basicIdxReadPA {α:Type u} [BEq α] [LawfulBEq α] (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (h:List.idxOf a l<l.length) : l.get ⟨List.idxOf a l,h⟩=a := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l ih=>
    have eq:=basicIdxConsCF a b l
    cases e:b==a with
    | true=>
      have ez:List.idxOf a (b::l)=0:=eq.trans (by rw [e];rfl)
      exact (basicIdxAtEqCF (b::l) _ 0 h ((nLtIff _ _).mp (zero l.length)) ez).trans (eq_of_beq e)
    | false=>
      have es:List.idxOf a (b::l)=List.idxOf a l+1:=eq.trans (by rw [e];rfl)
      have h': List.idxOf a l+1 < l.length+1:=es ▸ h
      have ht : List.idxOf a l<l.length:=(nLtIff _ _).mp (unshift l.length _ ((nLtIff _ _).mpr h'))
      exact (basicIdxAtEqCF (b::l) _ _ h h' es).trans (ih ht)
theorem basicIdxUpperPA {α:Type u} [BEq α] (s:BasicLEShift) (a:α) (l:List α) : List.idxOf a l≤l.length := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons b l ih=>
    rw [basicIdxConsCF]
    cases e:b==a with
    | true=>exact Nat.zero_le _
    | false=>exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr ih))
theorem basicIdxMinimalPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (a:α) (l:List α) (i:Nat) (hi:i<l.length) (h:l.get ⟨i,hi⟩=a) : List.idxOf a l≤i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih=>
    have e:=basicIdxConsCF a b l
    cases i with
    | zero=>
      change b=a at h
      cases h
      rw [e,beq_self_eq_true]
      exact Nat.le_refl _
    | succ i=>
      rw [e]
      cases e:b==a with
      | true=>exact Nat.zero_le _
      | false=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
        exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr (ih i hi' h)))
theorem basicIdxBoundPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (a:α) (l:List α) (h:a∈l) : List.idxOf a l<l.length := by
  obtain ⟨i,hi⟩:=basicMemGetPA shift zero h
  exact Nat.lt_of_le_of_lt (basicIdxMinimalPA s unshift a l i.val i.isLt hi) i.isLt
abbrev BasicOutside := ∀ n i:Nat,(NLt i n→False)→NLe n i
abbrev BasicLenUnique := ∀ n m:Nat,NLe n m→NLe m n→n=m
theorem basicIdxAbsentPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (unique:BasicLenUnique) (a:α) (l:List α) (h:a∉l) : List.idxOf a l=l.length :=
  unique _ _ ((nLeIff _ _).mpr (basicIdxUpperPA s a l)) (outside _ _ (fun hn=>by
    have hi:List.idxOf a l<l.length:=(nLtIff _ _).mp hn
    exact h ((basicIdxReadPA unshift zero a l hi) ▸ basicGetMemPA unshift l ⟨_,hi⟩)))
theorem basicIdxConsEqPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) (h:b=a) : List.idxOf a (b::l)=0 := by
  have hi:0<(b::l).length:=(nLtIff _ _).mp (zero l.length)
  exact Nat.le_antisymm (basicIdxMinimalPA s unshift a (b::l) 0 hi h) (Nat.zero_le _)
theorem basicIdxConsNePA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (outside:BasicOutside) (unique:BasicLenUnique) (a b:α) (l:List α) (h:b≠a) : List.idxOf a (b::l)=List.idxOf a l+1 := by
  let d : Decidable (a∈l) := @decidable_of_decidable_of_iff (List.elem a l=true) (a∈l) (instDecidableEqBool _ _) (basicElemIffCF a l)
  cases d with
  | isTrue hm=>
    have hi:=basicIdxBoundPA shift unshift zero s a l hm
    have hj:List.idxOf a l+1<(b::l).length:=(nLtIff _ _).mp (shift l.length _ ((nLtIff _ _).mpr hi))
    have hm':a∈b::l:=List.Mem.tail _ hm
    have hk:=basicIdxBoundPA shift unshift zero s a (b::l) hm'
    apply Nat.le_antisymm (basicIdxMinimalPA s unshift a (b::l) _ hj (basicIdxReadPA unshift zero a l hi))
    have hr:=basicIdxReadPA unshift zero a (b::l) hk
    generalize he:List.idxOf a (b::l)=k at hk hr ⊢
    cases k with
    | zero=>exact False.elim (h hr)
    | succ k=>
      have ht:k<l.length:=(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr hk))
      exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr (basicIdxMinimalPA s unshift a l k ht hr)))
  | isFalse hm=>
    have hm':a∉b::l:=fun ha=>by cases ha with | head=>exact h rfl | tail _ ha=>exact hm ha
    rw [basicIdxAbsentPA s unshift zero outside unique a (b::l) hm',basicIdxAbsentPA s unshift zero outside unique a l hm]
    rfl
theorem basicIdxZeroIffPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) : List.idxOf a l=0↔l=[] ∨ l.head?=some a := by
  cases l with
  | nil=>exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  | cons b l=>
    have h0:0<(b::l).length:=(nLtIff _ _).mp (zero l.length)
    constructor
    · intro e
      have hh:List.idxOf a (b::l)<(b::l).length:=e.symm ▸ h0
      have hr:=basicIdxReadPA unshift zero a (b::l) hh
      exact Or.inr (congrArg some ((basicIdxAtEqCF (b::l) _ _ h0 hh e.symm).trans hr))
    · intro h
      cases h with
      | inl h=>exact nomatch h
      | inr h=>exact basicIdxConsEqPA s unshift zero a b l (Option.some.inj h)
theorem basicIdxHeadIffPA {α:Type u} [BEq α] [LawfulBEq α] (s:BasicLEShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) (hne:l≠[]) : List.idxOf a l=0↔l.head hne=a := by
  have h:=basicIdxZeroIffPA s unshift zero a l
  constructor
  · intro e
    cases h.mp e with
    | inl h=>exact False.elim (hne h)
    | inr h=>cases l with | nil=>exact False.elim (hne rfl) | cons b l=>exact Option.some.inj h
  · intro e
    apply h.mpr;apply Or.inr
    cases l with
    | nil=>exact False.elim (hne rfl)
    | cons b l=>exact congrArg some e
theorem basicIdxOptPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (a:α) (l:List α) (h:a∈l) : l.rotGetOpt (List.idxOf a l)=some a := by
  have hi:=basicIdxBoundPA shift unshift zero s a l h
  exact (rotGetSome l _ hi).trans (congrArg some (basicIdxReadPA unshift zero a l hi))
theorem basicIdxInjPA {α:Type u} [BEq α] [LawfulBEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (l:List α) (x y:α) (h:x∈l) :
    List.idxOf x l=List.idxOf y l↔x=y := by
  constructor
  · intro e
    have hi:=basicIdxBoundPA shift unshift zero s x l h
    have hj:List.idxOf y l<l.length:=e ▸ hi
    exact (basicIdxReadPA unshift zero x l hi).symm.trans ((basicIdxAtEqCF l _ _ hi hj e).trans (basicIdxReadPA unshift zero y l hj))
  · intro e;cases e;rfl
end Peanlib.ScopeListSum
