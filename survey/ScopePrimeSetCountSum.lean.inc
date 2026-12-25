namespace Peanlib.ScopeListSum

abbrev factorCountSum (s l : List Nat) := sumNat (s.map (fun p=>permCount p l))

theorem factorCountSumAbsent (a : Nat) (l s : List Nat) (h : a∉s) : factorCountSum s (a::l)=factorCountSum s l := by
  apply congrArg sumNat
  apply factorMapNatCongr
  intro p hp
  have ne : p≠a := fun eq=>h (Eq.mp (congrArg (fun t=>t∈s) eq) hp)
  exact if_neg ne

theorem factorCountSumPresent (a : Nat) (l s : List Nat) (nd : s.Nodup) (h : a∈s) : factorCountSum s (a::l)=factorCountSum s l+1 := by
  induction nd with
  | nil => cases h
  | @cons p s all nd ih =>
    by_cases e : p=a
    · subst p
      have tail := factorCountSumAbsent a l s (fun hm=>all a hm rfl)
      change (if a=a then permCount a l+1 else permCount a l)+factorCountSum s (a::l)=permCount a l+factorCountSum s l+1
      rw [if_pos rfl,tail]
      exact Nat.add_right_comm _ _ _
    · have hs : a∈s := by
        cases h with
        | head => exact False.elim (e rfl)
        | tail _ hm => exact hm
      change (if p=a then permCount p l+1 else permCount p l)+factorCountSum s (a::l)=permCount p l+factorCountSum s l+1
      rw [if_neg e,ih hs]
      exact (Nat.add_assoc _ _ _).symm

theorem factorCountSumLen (l : List Nat) : factorCountSum l.dedup l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change factorCountSum ((a::l).dedup) (a::l)=l.length+1
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]
      have hm : a∉l.dedup := fun ha=>h a ha rfl
      have zero := permCountZero a l (fun ha=>hm ((factorDedupMem a l).mpr ha))
      change (if a=a then permCount a l+1 else permCount a l)+factorCountSum l.dedup (a::l)=l.length+1
      rw [if_pos rfl,zero,factorCountSumAbsent a l _ hm,ih]
      exact Nat.add_comm _ _
    · rw [if_neg h]
      have hm : a∈l.dedup := by
        let : Decidable (a∈l.dedup) := factorsMemDec _ _
        apply Decidable.byContradiction
        intro no
        exact h (fun y hy e=>no (Eq.mpr (congrArg (fun t=>t∈l.dedup) e) hy))
      exact (factorCountSumPresent a l _ (factorDedupNodup _) hm).trans (congrArg (·+1) ih)

theorem factorMultiplicitySumValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique) (n : Nat) :
    (cleanPrimeFactorsList n).length=sumNat ((cleanPrimeFactorsList n).dedup.map (fun p=>Peanlib.FactorizationView.scalarFactor n p)) := by
  let l := cleanPrimeFactorsList n
  have maps : l.dedup.map (fun p=>permCount p l)=l.dedup.map (fun p=>Peanlib.FactorizationView.scalarFactor n p) :=
    factorMapNatCongr _ _ _ (fun p hp=>permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique n p)
  exact (factorCountSumLen l).symm.trans (congrArg sumNat maps)
end Peanlib.ScopeListSum
