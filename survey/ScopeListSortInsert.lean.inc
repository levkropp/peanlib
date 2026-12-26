namespace Peanlib.ScopeListSum
universe u v
def sortInsertPos {α:Type u} (r:α→α→Prop) [DecidableRel r] (a:α) : List α→Nat
  | []=>0
  | b::l=>if r a b then 0 else sortInsertPos r a l+1
theorem sortInsertPosBound {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    sortInsertPos r a l≤l.length := by
  induction l with
  | nil=>exact Nat.le_of_lt_succ ((nLtIff _ _).mp (zero 0))
  | cons b l ih=>
    change (if r a b then 0 else sortInsertPos r a l+1)≤l.length+1
    by_cases h:r a b
    · rw [if_pos h]
      exact Nat.le_of_lt_succ ((nLtIff _ _).mp (zero (l.length+1)))
    · rw [if_neg h]
      exact Nat.le_of_lt_succ ((nLtIff _ _).mp (shift (l.length+1) (sortInsertPos r a l) ((nLtIff _ _).mpr (Nat.lt_succ_of_le ih))))
theorem sortInsertAt {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    List.orderedInsert r a l=l.insertIdx (sortInsertPos r a l) a := by
  induction l with
  | nil=>
    have e:sortInsertPos r a ([]:List α)=0:=Nat.le_antisymm (sortInsertPosBound shift zero r a []) (Nat.zero_le _)
    rw [e];rfl
  | cons b l ih=>
    change (if r a b then a::b::l else b::List.orderedInsert r a l)=(b::l).insertIdx (if r a b then 0 else sortInsertPos r a l+1) a
    by_cases h:r a b
    · rw [if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h]
      exact congrArg (List.cons b) ih
theorem sortInsertLenPA {α:Type u} (len:VecLenUnique) (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    (List.orderedInsert r a l).length=l.length+1 := by
  rw [sortInsertAt shift zero r a l]
  have h:=rotInsertLen l (sortInsertPos r a l) a (sortInsertPosBound shift zero r a l)
  exact len _ _ ((nLeIff _ _).mpr (Nat.le_of_eq h)) ((nLeIff _ _).mpr (Nat.le_of_eq h.symm))
theorem sortNativeInsertPerm {α:Type u} (a:α) (l:List α) (i:Nat) (hi:i≤l.length) : List.Perm (l.insertIdx i a) (a::l) := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>exact List.Perm.refl _
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>exact List.Perm.refl _
    | succ i=>exact (List.Perm.cons b (ih i (Nat.le_of_succ_le_succ hi))).trans (List.Perm.swap a b l)
theorem sortInsertPermPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    List.Perm (List.orderedInsert r a l) (a::l) := by
  rw [sortInsertAt shift zero r a l]
  exact sortNativeInsertPerm a l _ (sortInsertPosBound shift zero r a l)
theorem sortConsMemIff {α:Type u} (a b:α) (l:List α) : a∈b::l↔a=b∨a∈l := by
  constructor
  · intro h
    cases h with
    | head=>exact Or.inl rfl
    | tail _ h=>exact Or.inr h
  · intro h
    cases h with
    | inl e=>cases e;exact List.Mem.head _
    | inr h=>exact List.Mem.tail _ h
theorem sortInsertMemPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a b:α) (l:List α) :
    a∈List.orderedInsert r b l↔a=b∨a∈l :=
  let h:=sortInsertPermPA shift zero r b l
  (Iff.intro (rotPermMem h) (rotPermMem h.symm)).trans (sortConsMemIff a b l)
theorem sortPermPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (l:List α) :
    List.Perm (List.insertionSort r l) l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>exact (sortInsertPermPA shift zero r a (List.insertionSort r l)).trans (List.Perm.cons a ih)
theorem sortMemPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    a∈List.insertionSort r l↔a∈l :=
  let h:=sortPermPA shift zero r l
  ⟨rotPermMem h,rotPermMem h.symm⟩
theorem sortLenPA {α:Type u} (len:VecLenUnique) (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (l:List α) :
    (List.insertionSort r l).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (sortInsertLenPA len shift zero r a (List.insertionSort r l)).trans (congrArg Nat.succ ih)
theorem sortConsForallPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) (h:∀ b∈l,r a b) :
    List.insertionSort r (a::l)=a::List.insertionSort r l := by
  have h':∀ b∈List.insertionSort r l,r a b:=fun b hb=>h b ((sortMemPA shift zero r b l).mp hb)
  change List.orderedInsert r a (List.insertionSort r l)=_
  generalize he:List.insertionSort r l=q at h' ⊢
  cases q with
  | nil=>rfl
  | cons b l=>
    change (if r a b then a::b::l else b::List.orderedInsert r a l)=_
    exact if_pos (h' b (List.Mem.head _))
theorem sortNativeInsertSublist {α:Type u} (a:α) (l:List α) (i:Nat) (hi:i≤l.length) : List.Sublist l (l.insertIdx i a) := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>exact List.Sublist.cons _ List.Sublist.slnil
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>exact List.Sublist.cons _ (List.Sublist.refl _)
    | succ i=>exact List.Sublist.cons_cons b (ih i (Nat.le_of_succ_le_succ hi))
theorem sortInsertSublistPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    List.Sublist l (List.orderedInsert r a l) := by
  rw [sortInsertAt shift zero r a l]
  exact sortNativeInsertSublist a l _ (sortInsertPosBound shift zero r a l)
end Peanlib.ScopeListSum
