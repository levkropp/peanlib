namespace Peanlib.ScopeListSum
universe u
abbrev BasicLenUnique := ∀ n m:Nat,NLe n m→NLe m n→n=m
def basicUpFinPA (shift:VecShift) {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))⟩
def basicZeroFinPA (zero:VecZero) (n:Nat) : Fin (n+1) := ⟨0,(nLtIff _ _).mp (zero n)⟩
def basicDownFinPA (unshift:VecUnshift) {n:Nat} (i:Fin (n+1)) (h:0<i.val) : Fin n :=
  match i with
  | ⟨0,_hi⟩=>False.elim (Nat.lt_irrefl _ h)
  | ⟨k+1,hi⟩=>⟨k,(nLtIff _ _).mp (unshift n k ((nLtIff _ _).mpr hi))⟩
theorem basicDownFinValuePA (unshift:VecUnshift) {n:Nat} (i:Fin (n+1)) (h:0<i.val) : (basicDownFinPA unshift i h).val+1=i.val := by
  obtain ⟨i,hi⟩:=i
  cases i with | zero=>exact False.elim (Nat.lt_irrefl _ h) | succ i=>rfl
theorem basicDownFinOrderPA (unshift:VecUnshift) {n:Nat} (i j:Fin (n+1)) (hi:0<i.val) (hj:0<j.val) (h:i.val<j.val) : (basicDownFinPA unshift i hi).val<(basicDownFinPA unshift j hj).val := by
  have e:(basicDownFinPA unshift i hi).val+1<(basicDownFinPA unshift j hj).val+1:=by rw [basicDownFinValuePA,basicDownFinValuePA];exact h
  exact (nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr e))
theorem basicDownReadPA {α:Type u} (unshift:VecUnshift) (b:α) (l:List α) (i:Fin (b::l).length) (h:0<i.val) : l.get (basicDownFinPA unshift i h)=(b::l).get i := by
  obtain ⟨i,hi⟩:=i
  cases i with | zero=>exact False.elim (Nat.lt_irrefl _ h) | succ i=>rfl
def basicEmbeddingCF {α:Type u} (l t:List α) : Prop := ∃ f:Fin l.length→Fin t.length,
    (∀ i j,i.val<j.val→(f i).val<(f j).val) ∧ ∀ i,l.get i=t.get (f i)
theorem basicNilSubCF {α:Type u} (l:List α) : ([]:List α).Sublist l := by induction l with | nil=>exact List.Sublist.slnil | cons a l ih=>exact List.Sublist.cons _ ih
theorem basicEmbeddingSkipPA {α:Type u} (shift:VecShift) (l t:List α) (b:α) (h:basicEmbeddingCF l t) : basicEmbeddingCF l (b::t) := by
  obtain ⟨f,hf,hr⟩:=h
  exact ⟨fun i=>basicUpFinPA shift (f i),fun i j hij=>(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr (hf i j hij))),hr⟩
def basicEmbKeepMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (a:α) (f:Fin l.length→Fin t.length) (i:Fin (a::l).length) : Fin (a::t).length :=
  match i with
  | ⟨0,_⟩=>basicZeroFinPA zero _
  | ⟨k+1,h⟩=>basicUpFinPA shift (f ⟨k,(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr h))⟩)
theorem basicEmbeddingKeepPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (l t:List α) (h:basicEmbeddingCF l t) : basicEmbeddingCF (a::l) (a::t) := by
  obtain ⟨f,hf,hr⟩:=h
  refine ⟨basicEmbKeepMapPA shift unshift zero a f,?_,?_⟩
  · intro i j hij
    obtain ⟨i,hi⟩:=i;obtain ⟨j,hj⟩:=j
    cases i with
    | zero=>cases j with
      | zero=>exact False.elim (Nat.lt_irrefl _ hij)
      | succ j=>exact (nLtIff _ _).mp (zero _)
    | succ i=>cases j with
      | zero=>exact False.elim (Nat.not_lt_zero _ hij)
      | succ j=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
        have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
        have h':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
        exact (nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr (hf ⟨i,hi'⟩ ⟨j,hj'⟩ h')))
  · intro i
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero=>rfl
    | succ i=>exact hr ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))⟩
theorem basicSubToEmbedPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (h:l.Sublist t) : basicEmbeddingCF l t := by
  induction h with
  | slnil=>exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | @cons l t a h ih=>exact basicEmbeddingSkipPA shift l t a ih
  | @cons_cons l t a h ih=>exact basicEmbeddingKeepPA shift unshift zero a l t ih
theorem basicEmbedTailDecompPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l t:List α) (h:basicEmbeddingCF (a::l) (b::t)) :
    basicEmbeddingCF (a::l) t ∨ a=b ∧ basicEmbeddingCF l t := by
  obtain ⟨f,hf,hr⟩:=h
  let i0:Fin (a::l).length:=basicZeroFinPA zero l.length
  have e0:=hr i0
  cases e:(f i0).val with
  | zero=>
    have hfe:f i0=basicZeroFinPA zero t.length:=Fin.eq_of_val_eq e
    have eq:a=b:=by rw [hfe] at e0;exact e0
    right
    refine ⟨eq,?_⟩
    have hpos:∀ i:Fin l.length,0<(f (basicUpFinPA shift i)).val:=fun i=>by
      have h':=hf i0 (basicUpFinPA shift i) ((nLtIff _ _).mp (zero i.val))
      exact e ▸ h'
    refine ⟨fun i=>basicDownFinPA unshift (f (basicUpFinPA shift i)) (hpos i),?_,?_⟩
    · intro i j hij
      exact basicDownFinOrderPA unshift _ _ (hpos i) (hpos j) (hf _ _ ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hij))))
    · intro i
      exact (hr (basicUpFinPA shift i)).trans (basicDownReadPA unshift b t _ (hpos i)).symm
  | succ k=>
    left
    have hpos:∀ i:Fin (a::l).length,0<(f i).val:=fun i=>by
      by_cases hi:i.val=0
      · have eq:i=i0:=Fin.eq_of_val_eq hi
        rw [eq,e];exact (nLtIff _ _).mp (zero k)
      · have hp:0<i.val:=Nat.pos_of_ne_zero hi
        have hh:=hf i0 i hp
        exact Nat.lt_trans (e.symm ▸ (nLtIff _ _).mp (zero k)) hh
    refine ⟨fun i=>basicDownFinPA unshift (f i) (hpos i),?_,?_⟩
    · intro i j hij;exact basicDownFinOrderPA unshift _ _ (hpos i) (hpos j) (hf i j hij)
    · intro i;exact (hr i).trans (basicDownReadPA unshift b t _ (hpos i)).symm
theorem basicEmbedToSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l t:List α) (h:basicEmbeddingCF l t) : l.Sublist t := by
  induction t generalizing l with
  | nil=>cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>
      obtain ⟨f,_,_⟩:=h
      exact False.elim (Nat.not_lt_zero _ (f (basicZeroFinPA zero l.length)).isLt)
  | cons b t ih=>cases l with
    | nil=>exact basicNilSubCF (b::t)
    | cons a l=>
      cases basicEmbedTailDecompPA shift unshift zero a b l t h with
      | inl h=>exact List.Sublist.cons _ (ih _ h)
      | inr bran=>
        obtain ⟨he,htail⟩:=bran
        cases he
        exact List.Sublist.cons_cons _ (ih _ htail)
theorem basicConsSublistIffPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l t:List α) : (a::l).Sublist (b::t)↔(a::l).Sublist t ∨ a=b ∧ l.Sublist t := by
  constructor
  · intro h
    cases basicEmbedTailDecompPA shift unshift zero a b l t (basicSubToEmbedPA shift unshift zero h) with
    | inl h=>exact Or.inl (basicEmbedToSubPA shift unshift zero _ _ h)
    | inr h=>exact Or.inr ⟨h.1,basicEmbedToSubPA shift unshift zero _ _ h.2⟩
  · intro h
    cases h with
    | inl h=>exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingSkipPA shift _ _ b (basicSubToEmbedPA shift unshift zero h))
    | inr h=>obtain ⟨e,h⟩:=h;cases e;exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingKeepPA shift unshift zero a l t (basicSubToEmbedPA shift unshift zero h))
theorem basicSubLenPA {α:Type u} (s:BasicLEShift) {l t:List α} (h:l.Sublist t) : l.length≤t.length := by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons a h ih=>exact Nat.le.step ih
  | cons_cons a h ih=>exact (nLeIff _ _).mp (s _ _ ((nLeIff _ _).mpr ih))
theorem basicSubEqLenPA {α:Type u} (s:BasicLEShift) {l t:List α} (h:l.Sublist t) (he:l.length=t.length) : l=t := by
  induction h with
  | slnil=>rfl
  | @cons l t a h ih=>exact False.elim (Nat.not_succ_le_self _ (he ▸ basicSubLenPA s h))
  | cons_cons a h ih=>exact congrArg (List.cons a) (ih (Nat.succ.inj he))
theorem basicSubAntisymmPA {α:Type u} (s:BasicLEShift) (unique:BasicLenUnique) {l t:List α} (h:l.Sublist t) (g:t.Sublist l) : l=t :=
  basicSubEqLenPA s h (unique _ _ ((nLeIff _ _).mpr (basicSubLenPA s h)) ((nLeIff _ _).mpr (basicSubLenPA s g)))
theorem basicSubSingletonPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (s:BasicLEShift) (a:α) (l:List α) : l.Sublist [a]↔l=[] ∨ l=[a] := by
  constructor
  · intro h
    cases l with
    | nil=>exact Or.inl rfl
    | cons b l=>
      have he:(b::l).length≤1:=basicSubLenPA s h
      cases l with
      | nil=>exact Or.inr (basicSubEqLenPA s h rfl)
      | cons c l=>exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) he))
  · intro h
    cases h with
    | inl e=>cases e;exact basicNilSubCF [a]
    | inr e=>cases e;exact basicEmbedToSubPA shift unshift zero _ _ (basicEmbeddingKeepPA shift unshift zero a [] [] (basicSubToEmbedPA shift unshift zero List.Sublist.slnil))
end Peanlib.ScopeListSum
