namespace Peanlib.ScopeListSum
abbrev SortNumericLE := ∀ a d i j:Nat,NLe i j→NLe (a+d*i) (a+d*j)
abbrev SortNumericLT := ∀ a d i j:Nat,NLt 0 d→NLt i j→NLt (a+d*i) (a+d*j)
theorem sortRangePrimeLen (a n d:Nat) : (List.range' a n d).length=n := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ (ih (a+d))
theorem sortRangePrimeOpt (a n d i:Nat) (h:i<n) : (List.range' a n d).rotGetOpt i=some (a+d*i) := by
  induction n generalizing a i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>cases i with
    | zero=>exact congrArg some (Nat.add_zero a).symm
    | succ i=>
      change (List.range' (a+d) n d).rotGetOpt i=some (a+d*(i+1))
      exact (ih (a+d) i (Nat.lt_of_succ_lt_succ h)).trans (congrArg some ((Nat.add_assoc a d (d*i)).trans ((congrArg (a+·) (Nat.add_comm d (d*i))).trans (congrArg (a+·) (Nat.mul_succ d i).symm))))
theorem sortRangePrimeGet (a n d:Nat) (i:Fin (List.range' a n d).length) :
    (List.range' a n d).get i=a+d*i.val :=
  Option.some.inj ((rotGetSome _ i.val i.isLt).symm.trans (sortRangePrimeOpt a n d i.val (Eq.mp (congrArg (fun z=>i.val<z) (sortRangePrimeLen a n d)) i.isLt)))
theorem sortRangePrimeLEPA (law:SortNumericLE) (a n d:Nat) :
    ∀ i j:Fin (List.range' a n d).length,i.val≤j.val→(List.range' a n d).get i≤(List.range' a n d).get j := by
  intro i j h
  rw [sortRangePrimeGet,sortRangePrimeGet]
  exact (nLeIff _ _).mp (law a d i.val j.val ((nLeIff _ _).mpr h))
theorem sortRangePrimeLTPA (law:SortNumericLT) (a n d:Nat) (hd:d≠0) :
    ∀ i j:Fin (List.range' a n d).length,i.val<j.val→(List.range' a n d).get i<(List.range' a n d).get j := by
  intro i j h
  rw [sortRangePrimeGet,sortRangePrimeGet]
  exact (nLtIff _ _).mp (law a d i.val j.val ((nLtIff _ _).mpr (Nat.pos_of_ne_zero hd)) ((nLtIff _ _).mpr h))
theorem sortRangeLoopLen (n:Nat) (acc:List Nat) : (List.range.loop n acc).length=n+acc.length := by
  induction n generalizing acc with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>exact (ih (n::acc)).trans ((Nat.add_succ n acc.length).trans (Nat.succ_add n acc.length).symm)
theorem sortRangeLoopTail (n:Nat) (acc:List Nat) (j:Nat) : (List.range.loop n acc).rotGetOpt (n+j)=acc.rotGetOpt j := by
  induction n generalizing acc j with
  | zero=>exact congrArg acc.rotGetOpt (Nat.zero_add j)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt (n+1+j)=acc.rotGetOpt j
    exact (congrArg (List.range.loop n (n::acc)).rotGetOpt ((Nat.succ_add n j).trans (Nat.add_succ n j).symm)).trans (ih (n::acc) (j+1))
theorem sortRangeLoopOpt (n:Nat) (acc:List Nat) (i:Nat) (hi:i<n) : (List.range.loop n acc).rotGetOpt i=some i := by
  induction n generalizing acc i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt i=some i
    by_cases h:i<n
    · exact ih (n::acc) i h
    · have e:i=n:=Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_gt h)
      subst i
      exact sortRangeLoopTail n (n::acc) 0
theorem sortRangeGet (n:Nat) (i:Fin (List.range n).length) : (List.range n).get i=i.val := by
  have hlen:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) hlen) i.isLt
  exact Option.some.inj ((rotGetSome _ i.val i.isLt).symm.trans (sortRangeLoopOpt n [] i.val hi))
theorem sortRangeLTPA (law:SortNumericLT) (n:Nat) :
    ∀ i j:Fin (List.range n).length,i.val<j.val→(List.range n).get i<(List.range n).get j := by
  intro i j h
  rw [sortRangeGet,sortRangeGet]
  have h':0+1*i.val<0+1*j.val:=(nLtIff _ _).mp (law 0 1 i.val j.val ((nLtIff _ _).mpr (Nat.zero_lt_succ 0)) ((nLtIff _ _).mpr h))
  rw [Nat.zero_add,Nat.one_mul,Nat.zero_add,Nat.one_mul] at h'
  exact h'
end Peanlib.ScopeListSum
