namespace Peanlib.ScopeListSum

theorem divisorBoundsSecondPos (law : DivPairBoundsLaw) (n a b : Nat) (hn:n≠0) (e:a*b=n) : 0<b := by
  apply Decidable.byContradiction
  intro bad
  apply law n a b hn e
  intro ha rest
  apply rest
  intro bound rest
  apply rest
  intro q hb
  exact bad ((nLtIff _ _).mp hb)

theorem divisorPairComponentsNonzero (law : DivPairBoundsLaw) (active : DivPairActiveLaw)
    (n : Nat) (p : DivPair) (h:p∈divisorPairList n) : p.1≠0 ∧ p.2≠0 := by
  have m := divisorPairMembershipForward active n p h
  exact ⟨Nat.ne_of_gt (divisorBoundsPos law n p.1 p.2 m.2 m.1),
    Nat.ne_of_gt (divisorBoundsSecondPos law n p.1 p.2 m.2 m.1)⟩

theorem divisorPairFstMemScalar (law : DivPairBoundsLaw) (active : DivPairActiveLaw)
    (n : Nat) (p : DivPair) (h:p∈divisorPairList n) : p.1∈divisorNatList n := by
  have m := divisorPairMembershipForward active n p h
  have pa := divisorBoundsPos law n p.1 p.2 m.2 m.1
  have al := divisorBoundsLe law n p.1 p.2 m.2 m.1
  change p.1∈divNatFilter n (List.range' 1 n)
  exact (divNatFilterMem n _ p.1).mpr ⟨(divisorRangeMem 1 n p.1).mpr
    ⟨pa,Eq.mpr (congrArg (Nat.lt p.1) (Nat.add_comm 1 n)) (Nat.lt_succ_of_le al)⟩,⟨p.2,m.1.symm⟩⟩

theorem divisorPairSndMemScalar (law : DivPairBoundsLaw) (active : DivPairActiveLaw) (swapLaw : DivPairSwapLaw)
    (n : Nat) (p : DivPair) (h:p∈divisorPairList n) : p.2∈divisorNatList n :=
  divisorPairFstMemScalar law active n p.swap ((divisorPairSwapMem law active swapLaw n p).mpr h)

end Peanlib.ScopeListSum

