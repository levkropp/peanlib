namespace Peanlib.ScopeListSum
universe u
abbrev SortStrict := ∀ i j:Nat,NLe i j→(i=j→False)→NLt i j
abbrev SortLEShift := ∀ i j:Nat,NLe i j→NLe (i+1) (j+1)
abbrev SortLEUnshift := ∀ i j:Nat,NLe (i+1) (j+1)→NLe i j
abbrev SortTrans := ∀ i j k:Nat,NLt i j→NLt j k→NLt i k
abbrev SortReverseOrder := ∀ n i j x y:Nat,i+x+1=n→j+y+1=n→NLt i j→NLt y x
theorem sortPairIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (l:List α) :
    List.Pairwise r l↔∀ (i j:Fin l.length),i.val<j.val→r (l.get i) (l.get j) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i j h;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | @cons a l hhead htail ih=>
      intro i j hij
      obtain ⟨i,hi⟩:=i
      obtain ⟨j,hj⟩:=j
      cases i with
      | zero=>cases j with
        | zero=>exact False.elim (Nat.lt_irrefl _ hij)
        | succ j=>
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          exact hhead _ (rotGetMem l j hj')
      | succ i=>cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ hij)
        | succ j=>
          have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          have hij':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
          exact ih ⟨i,hi'⟩ ⟨j,hj'⟩ hij'
  · intro h
    induction l with
    | nil=>exact List.Pairwise.nil
    | cons a l ih=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨j,hj,e⟩:=rotMemGet hb
        have hj':j+1<l.length+1:=(nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
        have h0:0<l.length+1:=(nLtIff _ _).mp (zero l.length)
        have h' := h ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j))
        change r a (l.get ⟨j,hj⟩) at h'
        exact e ▸ h'
      · apply ih
        intro i j hij
        have hi':i.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
        have hj':j.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))
        have h':i.val+1<j.val+1:=(nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij))
        exact h ⟨i.val+1,hi'⟩ ⟨j.val+1,hj'⟩ h'
theorem sortWeakIndexPA {α:Type u} (strict:SortStrict) (r:α→α→Prop) (refl:∀ a,r a a) (l:List α) :
    (∀ (i j:Fin l.length),i.val≤j.val→r (l.get i) (l.get j))↔(∀ (i j:Fin l.length),i.val<j.val→r (l.get i) (l.get j)) := by
  constructor
  · intro h i j hij
    exact h i j (Nat.le_of_lt hij)
  · intro h i j hij
    by_cases eq:i.val=j.val
    · have e:i=j:=Fin.eq_of_val_eq eq
      cases e
      exact refl _
    · exact h i j ((nLtIff _ _).mp (strict i.val j.val ((nLeIff _ _).mpr hij) eq))
def sortLECF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val≤j.val→l.get i≤l.get j
def sortGECF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val≤j.val→l.get j≤l.get i
def sortLTCF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val<j.val→l.get i<l.get j
def sortGTCF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val<j.val→l.get j<l.get i
theorem sortLEPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortLECF l↔List.Pairwise (·≤·) l :=
  (sortWeakIndexPA strict (·≤·) le_refl l).trans (sortPairIndexPA shift unshift zero (·≤·) l).symm
theorem sortGEPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortGECF l↔List.Pairwise (·≥·) l :=
  (sortWeakIndexPA strict (·≥·) le_refl l).trans (sortPairIndexPA shift unshift zero (·≥·) l).symm
theorem sortLTPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF l↔List.Pairwise (·<·) l :=
  (sortPairIndexPA shift unshift zero (·<·) l).symm
theorem sortGTPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF l↔List.Pairwise (·>·) l :=
  (sortPairIndexPA shift unshift zero (·>·) l).symm
theorem sortLEGetElemPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) :
    sortLECF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i≤j→l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩ := by
  have h:=sortWeakIndexPA strict (·≤·) le_refl l
  exact ⟨fun p i j hi hj le=>h.mpr (h.mp p) ⟨i,hi⟩ ⟨j,hj⟩ le,fun p i j le=>h.mpr (h.mp (fun a b e=>p e)) i j le⟩
theorem sortGEGetElemPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) :
    sortGECF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j≤i→l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩ := by
  have h:=sortWeakIndexPA strict (·≥·) le_refl l
  exact ⟨fun p i j hi hj le=>h.mpr (h.mp p) ⟨j,hj⟩ ⟨i,hi⟩ le,fun p i j le=>h.mpr (h.mp (fun a b e=>p e)) i j le⟩
theorem sortLTGetElemPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i<j→l.get ⟨i,hi⟩<l.get ⟨j,hj⟩ := by
  have h:=sortPairIndexPA shift unshift zero (·<·) l
  exact ⟨fun p i j hi hj lt=>h.mp (h.mpr p) ⟨i,hi⟩ ⟨j,hj⟩ lt,fun p i j lt=>h.mp (h.mpr (fun a b e=>p e)) i j lt⟩
theorem sortGTGetElemPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j<i→l.get ⟨i,hi⟩<l.get ⟨j,hj⟩ := by
  have h:=sortPairIndexPA shift unshift zero (·>·) l
  exact ⟨fun p i j hi hj lt=>h.mp (h.mpr p) ⟨j,hj⟩ ⟨i,hi⟩ lt,fun p i j lt=>h.mp (h.mpr (fun a b e=>p e)) i j lt⟩
end Peanlib.ScopeListSum
