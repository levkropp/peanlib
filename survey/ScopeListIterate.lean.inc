namespace Peanlib.ScopeListSum
universe u
open Function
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

theorem iterLengthCF {α:Type u} (f:α→α) (a:α) (n:Nat) : (List.iterate f a n).length=n := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ (ih (f a))
theorem iterReadPA {α:Type u} (unshift:VecUnshift) (f:α→α) (a:α) (n i:Nat) (hi:i<n) :
    (List.iterate f a n).rotGetOpt i=some (f^[i] a) := by
  induction n generalizing a i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      rw [Function.iterate_succ_apply]
      exact ih (f a) i ((nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi)))
theorem iterNilPA {α:Type u} (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a:α) (n:Nat) :
    List.iterate f a n=[]↔n=0 := by
  constructor
  · intro h
    cases n with
    | zero=>rfl
    | succ n=>
      have e:=iterReadPA unshift f a (n+1) 0 ((nLtIff _ _).mp (zero n))
      rw [h] at e
      nomatch e
  · intro h;cases h;rfl
theorem iterGetPA {α:Type u} (unshift:VecUnshift) (f:α→α) (a:α) (n:Nat) (i:Fin (List.iterate f a n).length) :
    (List.iterate f a n).get i=f^[i.val] a := by
  have hi:i.val<n:=Eq.mp (congrArg (fun n=>i.val<n) (iterLengthCF f a n)) i.isLt
  exact Option.some.inj ((rotGetSome _ i.val i.isLt).symm.trans (iterReadPA unshift f a n i.val hi))
theorem iterMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a b:α) (n:Nat) :
    b∈List.iterate f a n↔∃ i:Nat,i<n ∧ b=f^[i] a := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    exact ⟨i.val,Eq.mp (congrArg (fun n=>i.val<n) (iterLengthCF f a n)) i.isLt,e.symm.trans (iterGetPA unshift f a n i)⟩
  · intro h
    obtain ⟨i,hi,e⟩:=h
    let k:Fin (List.iterate f a n).length:=⟨i,(iterLengthCF f a n).symm ▸ hi⟩
    have hk:=iterGetPA unshift f a n k
    exact (basicGetMemPA unshift _ k) |> fun hm=> (hk.trans e.symm) ▸ hm
theorem iterRangeMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:α→α) (a:α) :
    (List.range n).map (fun i=>f^[i] a)=List.iterate f a n := by
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  have he:((List.range n).map (fun i=>f^[i] a)).length=(List.iterate f a n).length:=(basicMapLengthCF _ _).trans (hl.trans (iterLengthCF f a n).symm)
  apply basicExtGetPA shift zero _ _ he
  intro i hi hj
  have hb:i<(List.range n).length:=basicMapLengthCF _ _ ▸ hi
  have hread:=basicMapReadPA unshift (fun i=>f^[i] a) (List.range n) i hb hi
  exact hread.symm.trans ((congrArg (fun j=>f^[j] a) (sortRangeGet n ⟨i,hb⟩)).trans (iterGetPA unshift f a n ⟨i,hj⟩).symm)
theorem iterApplyAddCF {α:Type u} (f:α→α) (a:α) (m n:Nat) : f^[m+n] a=f^[n] (f^[m] a) := by
  induction m generalizing a with
  | zero=>rw [Nat.zero_add];rfl
  | succ m ih=>rw [Nat.succ_add,Function.iterate_succ_apply,Function.iterate_succ_apply f m a,ih]
theorem iterAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a:α) (m n:Nat) :
    List.iterate f a (m+n)=List.iterate f a m++List.iterate f (f^[m] a) n := by
  let l:=List.iterate f a m
  let r:=List.iterate f (f^[m] a) n
  have hl:l.length=m:=iterLengthCF f a m
  have hr:r.length=n:=iterLengthCF f _ n
  have he:(List.iterate f a (m+n)).length=(l++r).length:=(iterLengthCF f a (m+n)).trans ((rotAppendLen l r).trans ((congrArg (fun x=>x+r.length) hl).trans (congrArg (m+·) hr))).symm
  apply basicExtGetPA shift zero _ _ he
  intro i hi hj
  have hb:i<m+n:=iterLengthCF f a (m+n) ▸ hi
  apply Option.some.inj
  have hleft:=rotGetSome (List.iterate f a (m+n)) i hi
  have hright:=rotGetSome (l++r) i hj
  by_cases h:i<m
  · have hlt:i<l.length:=hl.symm ▸ h
    exact hleft.symm.trans ((iterReadPA unshift f a (m+n) i hb).trans ((iterReadPA unshift f a m i h).symm.trans ((rotGetAppendLeft l r i hlt).symm.trans hright)))
  · have em:m+(i-m)=i:=addSub (Nat.le_of_not_gt h)
    have hn:i-m<n:=by
      apply Nat.lt_of_not_ge
      intro hbad
      have e:m+n≤m+(i-m):=Nat.add_le_add_left hbad _
      exact Nat.not_lt_of_ge (em ▸ e) hb
    have e:l.length+(i-m)=i:=(congrArg (fun x=>x+(i-m)) hl).trans em
    have e2:(l++r).rotGetOpt i=r.rotGetOpt (i-m):=(congrArg (l++r).rotGetOpt e.symm).trans (rotGetAppendAt l r (i-m))
    have ef:f^[i] a=f^[i-m] (f^[m] a):=(congrArg (fun j=>f^[j] a) em.symm).trans (iterApplyAddCF f a m (i-m))
    exact hleft.symm.trans ((iterReadPA unshift f a (m+n) i hb).trans ((congrArg some ef).trans ((iterReadPA unshift f (f^[m] a) n (i-m) hn).symm.trans (e2.symm.trans hright))))
theorem iterTakeAllCF {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))
theorem iterTakePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a:α) (m n:Nat) :
    (List.iterate f a n).take m=List.iterate f a (min m n) := by
  by_cases h:m≤n
  · rw [Nat.min_eq_left h]
    have hml:m≤(List.iterate f a n).length:=(iterLengthCF f a n).symm ▸ h
    have he:((List.iterate f a n).take m).length=(List.iterate f a m).length:=(periodTakeLenCF _ _ hml).trans (iterLengthCF f a m).symm
    apply basicExtGetPA shift zero _ _ he
    intro i hi hj
    have hm:i<m:=periodTakeLenCF _ _ hml ▸ hi
    apply Option.some.inj
    exact (rotGetSome _ i hi).symm.trans ((periodTakeReadPA shift unshift zero _ _ _ hml hm).trans ((iterReadPA unshift f a n i (Nat.lt_of_lt_of_le hm h)).trans ((iterReadPA unshift f a m i hm).symm.trans (rotGetSome _ i hj))))
  · have hn:n≤m:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have e:min m n=n:=if_neg h
    rw [e]
    have hnm:(List.iterate f a n).length≤m:=(iterLengthCF f a n).symm ▸ hn
    exact iterTakeAllCF _ _ hnm
end Peanlib.ScopeListSum
