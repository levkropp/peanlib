namespace Peanlib.ScopeListSum
universe u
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

theorem rangeAdjPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α→α→Prop) (l:List α) :
    l.IsChain r↔∀ (i:Nat) (h:i+1<l.length),r (l.get ⟨i,Nat.lt_of_le_of_lt (Nat.le_succ i) h⟩) (l.get ⟨i+1,h⟩) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i hi;exact False.elim (Nat.not_lt_zero _ hi)
    | singleton a=>
      intro i hi
      exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp (unshift 0 i ((nLtIff _ _).mpr hi))))
    | @cons_cons a b l hab htail ih=>
      intro i hi
      cases i with
      | zero=>exact hab
      | succ i=>
        have h:i+1<(b::l).length:=(nLtIff _ _).mp (unshift (b::l).length (i+1) ((nLtIff _ _).mpr hi))
        exact ih i h
  · intro h
    induction l with
    | nil=>exact List.IsChain.nil
    | cons a l ih=>
      cases l with
      | nil=>exact List.IsChain.singleton a
      | cons b l=>
        have h0:1<(a::b::l).length:=(nLtIff _ _).mp (shift (b::l).length 0 (zero l.length))
        apply List.IsChain.cons_cons (h 0 h0)
        apply ih
        intro i hi
        exact h (i+1) ((nLtIff _ _).mp (shift (b::l).length (i+1) ((nLtIff _ _).mpr hi)))
theorem rangeChainPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:Nat→Nat→Prop) (n:Nat) :
    (List.range n).IsChain r↔∀ i:Nat,i<n-1→r i (i+1) := by
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  constructor
  · intro h i hi
    have hb:i+1<n:=(periodShiftBoundPA shift unshift zero i 1 n).mp hi
    have e:=(rangeAdjPA shift unshift zero r (List.range n)).mp h i (hl.symm ▸ hb)
    rw [sortRangeGet,sortRangeGet] at e
    exact e
  · intro h
    apply (rangeAdjPA shift unshift zero r (List.range n)).mpr
    intro i hi
    have hb:i+1<n:=hl ▸ hi
    rw [sortRangeGet,sortRangeGet]
    exact h i ((periodShiftBoundPA shift unshift zero i 1 n).mpr hb)
theorem rangeChainSuccPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:Nat→Nat→Prop) (n:Nat) :
    (List.range (n+1)).IsChain r↔∀ i:Nat,i<n→r i (i+1) := by
  have e:=rangeChainPA shift unshift zero r (n+1)
  rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at e
  exact e
theorem rangeHeadZeroPA (zero:VecZero) (n:Nat) : ∃ l:List Nat,List.range (n+1)=0::l := by
  have h:0<n+1:=(nLtIff _ _).mp (zero n)
  have e:=sortRangeLoopOpt (n+1) [] 0 h
  change (List.range (n+1)).rotGetOpt 0=some 0 at e
  cases _eq:List.range (n+1) with
  | nil=>
    rw [_eq] at e
    nomatch e
  | cons a l=>
    rw [_eq] at e
    have ea:a=0:=Option.some.inj e
    subst a
    exact ⟨l,rfl⟩
theorem rangeChainConsPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:Nat→Nat→Prop) (n a:Nat) :
    (a::List.range (n+1)).IsChain r↔r a 0 ∧ ∀ i:Nat,i<n→r i (i+1) := by
  obtain ⟨l,e⟩:=rangeHeadZeroPA zero n
  have h:=rangeChainSuccPA shift unshift zero r n
  rw [e] at h ⊢
  constructor
  · intro hc
    cases hc with
    | cons_cons h1 h2=>exact ⟨h1,h.mp h2⟩
  · intro hc
    exact List.IsChain.cons_cons hc.1 (h.mpr hc.2)
theorem rangesLengthPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List Nat) : l.ranges.map List.length=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (List.range a).length::(l.ranges.map (List.map (a+·))).map List.length=a::l
    have hl:(List.range a).length=a:=(sortRangeLoopLen a []).trans (Nat.add_zero a)
    have hm:(l.ranges.map (List.map (a+·))).map List.length=l.ranges.map List.length:=
      (basicMapComposePA shift unshift zero List.length (List.map (a+·)) l.ranges).symm.trans
        (basicMapCongrPA shift unshift zero l.ranges _ _ (fun t _=>basicMapLengthCF (a+·) t))
    exact congrArg₂ List.cons hl (hm.trans ih)
end Peanlib.ScopeListSum
