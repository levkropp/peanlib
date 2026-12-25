namespace Peanlib.ScopeListSum

theorem finLoopMapVal (n k : Nat) (h : k≤n) (acc : List (Fin n)) :
    (Fin.foldr.loop n (fun x l=>x::l) k h acc).map Fin.val = List.range.loop k (acc.map Fin.val) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (Fin.foldr.loop n (fun x l=>x::l) k _ (⟨k,h⟩::acc)).map Fin.val = List.range.loop k (k::acc.map Fin.val)
    exact ih (Nat.le_of_lt h) (⟨k,h⟩::acc)

theorem finRangeMapVal (n : Nat) : (List.finRange n).map Fin.val=List.range n :=
  finLoopMapVal n n (Nat.le_refl n) []

theorem rangeLoopLenClean (k : Nat) (acc : List Nat) : (List.range.loop k acc).length=k+acc.length := by
  induction k generalizing acc with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change (List.range.loop k (k::acc)).length=(k+1)+acc.length
    exact (ih (k::acc)).trans ((Nat.add_succ k acc.length).trans (Nat.succ_add k acc.length).symm)

theorem rangeLoopTail (k : Nat) (acc : List Nat) (j : Nat) :
    readNat (List.range.loop k acc) (k+j)=readNat acc j := by
  induction k generalizing acc j with
  | zero => exact congrArg (readNat acc) (Nat.zero_add j)
  | succ k ih =>
    change readNat (List.range.loop k (k::acc)) (k+1+j)=readNat acc j
    exact (congrArg (readNat (List.range.loop k (k::acc))) ((Nat.succ_add k j).trans (Nat.add_succ k j).symm)).trans (ih (k::acc) (j+1))

theorem rangeLoopRead (k : Nat) (acc : List Nat) (i : Nat) (h : i<k) :
    readNat (List.range.loop k acc) i=i := by
  induction k generalizing acc i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    change readNat (List.range.loop k (k::acc)) i=i
    by_cases hi : i<k
    · exact ih (k::acc) i hi
    · have e : i=k := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_gt hi)
      cases e
      exact rangeLoopTail k (k::acc) 0

theorem finRangeValLen (n : Nat) : ((List.finRange n).map Fin.val).length=n := by
  rw [finRangeMapVal]
  exact rangeLoopLenClean n []

theorem finRangeValRead (n i : Nat) (h : i<n) : readNat ((List.finRange n).map Fin.val) i=i := by
  rw [finRangeMapVal]
  exact rangeLoopRead n [] i h

theorem indexNatMem {l : List Nat} {x : Nat} (hx:x∈l) : ∃ i,i<l.length ∧ readNat l i=x := by
  induction hx with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail y hx ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem pairwiseNatIndexed (l : List Nat) (h : ∀ i j, i<j → j<l.length → readNat l i<readNat l j) :
    l.Pairwise (fun a b=>a<b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    constructor
    · intro b hb
      obtain ⟨i,hi,e⟩ := indexNatMem hb
      exact Eq.mp (congrArg (Nat.lt a) e) (h 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi))
    · exact ih (fun i j hij hj=>h (i+1) (j+1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))

theorem valMemMap {n : Nat} {l : List (Fin n)} {x : Fin n} (h:x∈l) :
    x.val∈l.map Fin.val := by
  induction h with
  | head l => exact List.Mem.head _
  | tail y h ih => exact List.Mem.tail y.val ih

theorem pairwiseValLift {n : Nat} (l : List (Fin n)) (h : (l.map Fin.val).Pairwise (fun a b=>a<b)) :
    l.Pairwise (fun a b=>a<b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    cases h with
    | cons h1 h2 => exact List.Pairwise.cons (fun y hy=>h1 y.val (valMemMap hy)) (ih h2)

def finRangeTrace (n i : Nat) : Nat := if i<n then readNat ((List.finRange n).map Fin.val) i else i

theorem finRangeTraceEq (n i : Nat) : finRangeTrace n i=i := by
  unfold finRangeTrace
  by_cases h : i<n
  · rw [if_pos h,finRangeValRead n i h]
  · rw [if_neg h]

abbrev FinEnumStep (a b n : Nat) :=
    ∀ i x, NLt i n → Cell a b i x → Cell a b (i+1) (x+1)

theorem finEnumStepLaw {a b n : Nat} (tf : Table a b (n+1) (finRangeTrace n)) : FinEnumStep a b n := by
  intro i x hi hx
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have e := cellUnique hx (tf i old)
  have ex := e.trans (finRangeTraceEq n i)
  have ey : finRangeTrace n (i+1)=x+1 := (finRangeTraceEq n (i+1)).trans (congrArg Nat.succ ex).symm
  exact Eq.mp (congrArg (Cell a b (i+1)) ey) (tf (i+1) fresh)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem readMapFinGet {n : Nat} (l : List (Fin n)) (i : Fin l.length) :
    readNat (l.map Fin.val) i.val=(l.get i).val := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero => rfl
    | succ j => exact ih ⟨j,Nat.lt_of_succ_lt_succ hj⟩

theorem finiteMapLen {α β : Type} (f : α→β) (l : List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

theorem finRangeLenClean (n : Nat) : (List.finRange n).length=n :=
  (finiteMapLen Fin.val (List.finRange n)).symm.trans (finRangeValLen n)

end Peanlib.ScopeListSum
