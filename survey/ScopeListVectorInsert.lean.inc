namespace Peanlib.ScopeListSum
universe u
theorem rotInsertLen {α:Type u} (l:List α) (i:Nat) (a:α) (hi:i≤l.length) :
    (l.insertIdx i a).length=l.length+1 := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ hi))
theorem rotEraseLenSucc {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : (l.eraseIdx i).length+1=l.length := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i (Nat.lt_of_succ_lt_succ hi))
theorem rotEraseLen {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : (l.eraseIdx i).length=l.length-1 :=
  congrArg (·-1) (rotEraseLenSucc l i hi)
def vecInsert {α:Type u} {n:Nat} (a:α) (i:Fin (n+1)) (v:Vect α n) : Vect α (n+1) :=
  ⟨v.val.insertIdx i.val a,(rotInsertLen v.val i.val a (v.property.symm ▸ Nat.le_of_lt_succ i.isLt)).trans (congrArg Nat.succ v.property)⟩
def vecErase {α:Type u} {n:Nat} (i:Fin n) (v:Vect α n) : Vect α (n-1) :=
  ⟨v.val.eraseIdx i.val,(rotEraseLen v.val i.val (v.property.symm ▸ i.isLt)).trans (congrArg (·-1) v.property)⟩
theorem vecInsertListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a:α) (i:Fin (n+1)) (v:Vect α n) :
    (vecInsert a i v).val=v.val.insertIdx i.val a := by
  apply rotExtOpt
  intro j
  by_cases hj:j<n+1
  · exact (vecOptChecked len _ j hj).trans (rotGetSome _ _ ((vecLenValue len (vecInsert a i v)).symm ▸ hj)).symm
  · have hh:n+1≤j:=(nLeIff _ _).mp (outside _ _ (fun h=>hj ((nLtIff _ _).mp h)))
    have he:(vecInsert a i v).val.length≤j:=(vecLenValue len _).symm ▸ hh
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem vecEraseListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (i:Fin n) (v:Vect α n) :
    (vecErase i v).val=v.val.eraseIdx i.val := by
  apply rotExtOpt
  intro j
  by_cases hj:j<n-1
  · exact (vecOptChecked len _ j hj).trans (rotGetSome _ _ ((vecLenValue len (vecErase i v)).symm ▸ hj)).symm
  · have hh:n-1≤j:=(nLeIff _ _).mp (outside _ _ (fun h=>hj ((nLtIff _ _).mp h)))
    have he:(vecErase i v).val.length≤j:=(vecLenValue len _).symm ▸ hh
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem rotEraseInsertSelf {α:Type u} (l:List α) (i:Nat) (a:α) (hi:i≤l.length) :
    (l.insertIdx i a).eraseIdx i=l := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons b) (ih i (Nat.le_of_succ_le_succ hi))
theorem vecEraseInsertSelfPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a:α) (v:Vect α n) (i:Fin (n+1)) :
    vecErase i (vecInsert a i v)=v :=
  vecToListInjective outside _ _ (rotEraseInsertSelf v.val i.val a ((vecLenValue len v).symm ▸ Nat.le_of_lt_succ i.isLt))
theorem rotInsertComm {α:Type u} (l:List α) (i j:Nat) (a b:α) (h:i≤j) (hj:j≤l.length) :
    (l.insertIdx i a).insertIdx (j+1) b=(l.insertIdx j b).insertIdx i a := by
  induction l generalizing i j with
  | nil=>
    cases j with
    | zero=>cases i with
      | zero=>rfl
      | succ i=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ j=>exact False.elim (Nat.not_succ_le_zero _ hj)
  | cons c l ih=>cases i with
    | zero=>rfl
    | succ i=>cases j with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
      | succ j=>exact congrArg (List.cons c) (ih i j (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ hj))
theorem vecInsertCommPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a b:α) (i j:Fin (n+1)) (h:i≤j) (v:Vect α n) :
    vecInsert b j.succ (vecInsert a i v)=vecInsert a (Fin.castSucc i) (vecInsert b j v) :=
  vecToListInjective outside _ _ (rotInsertComm v.val i.val j.val a b h ((vecLenValue len v).symm ▸ Nat.le_of_lt_succ j.isLt))
theorem rotEraseInsertGE {α:Type u} (l:List α) (i j:Nat) (a:α) (h:j≤i) (hi:i<l.length) :
    (l.insertIdx j a).eraseIdx (i+1)=(l.eraseIdx i).insertIdx j a := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih=>cases j with
    | zero=>rfl
    | succ j=>cases i with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
      | succ i=>exact congrArg (List.cons b) (ih i j (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ hi))
theorem rotEraseInsertLT {α:Type u} (l:List α) (i j:Nat) (a:α) (h:i<j) (hj:j≤l.length) :
    (l.insertIdx j a).eraseIdx i=(l.eraseIdx i).insertIdx (j-1) a := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hj))
  | cons b l ih=>cases j with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ j=>cases i with
      | zero=>rfl
      | succ i=>
        cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
        | succ j=>exact congrArg (List.cons b) (ih i (j+1) (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ hj))
theorem vecPredBound (n j:Nat) (hj:j<n+1) (hp:0<j) : j-1<n := by
  cases j with
  | zero=>exact False.elim (Nat.not_lt_zero _ hp)
  | succ j=>exact Nat.lt_of_succ_lt_succ hj
def vecPredAbove {n:Nat} (p:Fin n) (i:Fin (n+1)) : Fin n :=
  if h:p.castSucc<i then ⟨i.val-1,vecPredBound n i.val i.isLt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)⟩
  else ⟨i.val,Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) p.isLt⟩
theorem vecEraseInsertApartPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a:α) (v:Vect α (n+1)) (i:Fin (n+1)) (j:Fin (n+2)) :
    vecErase (j.succAbove i) (vecInsert a j v)=vecInsert a (vecPredAbove i j) (vecErase i v) := by
  apply vecToListInjective outside
  change (v.val.insertIdx j.val a).eraseIdx (j.succAbove i).val=(v.val.eraseIdx i.val).insertIdx (vecPredAbove i j).val a
  unfold Fin.succAbove vecPredAbove
  by_cases h:i.castSucc<j
  · rw [if_pos h,dif_pos h]
    exact rotEraseInsertLT v.val i.val j.val a h ((vecLenValue len v).symm ▸ Nat.le_of_lt_succ j.isLt)
  · rw [if_neg h,dif_neg h]
    exact rotEraseInsertGE v.val i.val j.val a (Nat.le_of_not_gt h) ((vecLenValue len v).symm ▸ i.isLt)
theorem vecZeroSubsingleton {α:Type u} (outside:VecOutside) : Subsingleton (Vect α 0) :=
  ⟨fun a b=>vecExt outside a b (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))⟩
end Peanlib.ScopeListSum
