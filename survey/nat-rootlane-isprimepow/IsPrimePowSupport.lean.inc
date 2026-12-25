namespace Peanlib.Compare
abbrev PPPrimeNeg (n : Nat) := nPair (nle 2 n) (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n)
-- The second component is a universal proposition, not a function term.
abbrev PrimePowNeg (n : Nat) := nEx fun p => nPair (nle p n)
  (nEx fun k => nPair (nle k n) (nPair (PPPrimeNeg p) (nPair (nle 1 k) (nTrace (fun _ x => x*p) k n))))
abbrev BoundedPrimePow (n : Nat) := ∃ p, p ≤ n ∧ ∃ k, k ≤ n ∧ primeNat p ∧ 0 < k ∧ n = Nat.pow p k

instance ppSplitAnd {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∧ Q) :=
  ⟨Splits.split.elim (fun p => Splits.split.elim (fun q => Or.inl ⟨p,q⟩) (fun nq => Or.inr fun h => nq h.2)) (fun np => Or.inr fun h => np h.1)⟩

instance ppSplitBounded (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) : Splits (∃ k, k≤n ∧ P k) :=
  ⟨(splitWindow P n.succ).elim
    (fun ⟨k,h,p⟩ => Or.inl ⟨k,Nat.le_of_lt_succ h,p⟩)
    (fun no => Or.inr fun ⟨k,h,p⟩ => no ⟨k,Nat.lt_succ_of_le h,p⟩)⟩

theorem nPrimePowIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n : Nat) :
    PrimePowNeg n ↔ BoundedPrimePow n := by
  unfold PrimePowNeg BoundedPrimePow PPPrimeNeg
  exact nExistsIff fun p => nAndIff (nleIff p n)
    (nExistsIff fun k => nAndIff (nleIff k n)
      (nAndIff (nPrimeIff p) (nAndIff (nltIff 0 k) (nPowerIff total p k n))))

end Peanlib.Compare

