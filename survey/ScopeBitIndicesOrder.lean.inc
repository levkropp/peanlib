namespace Peanlib.ScopeListSum

abbrev BitShiftOrder := ∀ x y : Nat, NLt x y → NLt (x+1) (y+1)
abbrev BitPositive := ∀ x : Nat, NLt 0 (x+1)

theorem bitMapOrigin (l : List Nat) {x : Nat} (h : x∈l.map (·+1)) :
    ∃ y,y∈l ∧ x=y+1 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hm,e⟩ := ih h
      exact ⟨y,List.Mem.tail a hm,e⟩

theorem bitPairwiseMap (order : BitShiftOrder) (l : List Nat) (h : List.Pairwise (fun a b : Nat=>a<b) l) :
    List.Pairwise (fun a b : Nat=>a<b) (l.map (·+1)) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l head tail ih =>
    exact List.Pairwise.cons (fun y hy=>by
      obtain ⟨x,hx,e⟩ := bitMapOrigin l hy
      exact Eq.mpr (congrArg (Nat.lt (a+1)) e) ((nLtIff _ _).mp (order a x ((nLtIff _ _).mpr (head x hx))))) ih

theorem bitIndicesPairwise (order : BitShiftOrder) (pos : BitPositive) (n : Nat) :
    (cleanBitIndices n).Pairwise (fun a b : Nat=>a<b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nz : n=0
    · cases nz
      rw [bitIndicesZeroClean]
      exact List.Pairwise.nil
    · have small : n>>>1<n := digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero nz)
      have shifted := bitPairwiseMap order (cleanBitIndices (n>>>1)) (ih _ small)
      rw [bitIndicesStepClean n nz]
      cases cleanLand 1 n !=0 with
      | false => exact shifted
      | true =>
        exact List.Pairwise.cons (fun y hy=>by
          obtain ⟨x,_,e⟩ := bitMapOrigin (cleanBitIndices (n>>>1)) hy
          exact Eq.mpr (congrArg (Nat.lt 0) e) ((nLtIff _ _).mp (pos x))) shifted

theorem getMemNatClean (l : List Nat) (i : Fin l.length) : l.get i∈l := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail a (ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩)

theorem pairwiseGetLt (l : List Nat) (h : l.Pairwise (fun a b : Nat=>a<b)) (i j : Fin l.length)
    (hij : i.val<j.val) : l.get i<l.get j := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    cases h with
    | cons head tail =>
      obtain ⟨i,hi⟩ := i
      obtain ⟨j,hj⟩ := j
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (Nat.lt_irrefl _ hij)
        | succ j => exact head _ (getMemNatClean l ⟨j,Nat.lt_of_succ_lt_succ hj⟩)
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hij)
        | succ j => exact ih tail ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)

theorem bitPairwiseNodup (l : List Nat) (h : l.Pairwise (fun a b : Nat=>a<b)) : l.Nodup := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons head tail ih => exact List.Pairwise.cons (fun y hy=>Nat.ne_of_lt (head y hy)) ih

end Peanlib.ScopeListSum
