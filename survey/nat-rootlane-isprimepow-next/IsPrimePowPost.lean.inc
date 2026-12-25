namespace Peanlib.Compare

theorem ppBoundsNative (p k n : Nat) (hp : primeNat p) (hk : 0 < k) (e : Nat.pow p k = n) :
    p ≤ n ∧ k ≤ n := by
  have hne : p ≠ 1 := Nat.ne_of_gt hp.1
  have pa := Peanlib.Checked.nat_mul_le_pow.exportedNegative p hne k n
    ((nPowerIff Peanlib.Checked.power_total.exportedNegative p k n).mpr e.symm)
  have hmul := (nleIff (p*k) n).mp pa
  exact ⟨Nat.le_trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hk) hmul,
    Nat.le_trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (Nat.le_of_lt hp.1)) hmul⟩

instance ppUnboundedInner (p n : Nat) : Splits (∃ k, primeNat p ∧ 0 < k ∧ Nat.pow p k = n) :=
  ⟨splitReduced (fun k => primeNat p ∧ 0 < k ∧ Nat.pow p k = n) n.succ (fun k h =>
    ⟨k,Nat.lt_succ_of_le (ppBoundsNative p k n h.1 h.2.1 h.2.2).2,h⟩)⟩
instance ppUnboundedInnerStable (p n : Nat) : Stable (∃ k, primeNat p ∧ 0 < k ∧ Nat.pow p k = n) :=
  ⟨fun h => Splits.split.elim id (fun no => False.elim (h no))⟩
instance ppUnboundedOuterStable (n : Nat) : Stable (∃ p k, primeNat p ∧ 0 < k ∧ Nat.pow p k = n) :=
  by
    apply byBound n.succ
    intro p h
    obtain ⟨k,hp,hk,e⟩ := h
    exact ⟨p,Nat.lt_succ_of_le (ppBoundsNative p k n hp hk e).1,k,hp,hk,e⟩

-- A double-negative unique-prime witness is recovered through the already
-- constructive bounded prime-divisor search. Its uniqueness equality is
-- stable, so no general existential eliminator is assumed.
instance ippUniqueStable (n : Nat) :
    Stable (∃ p, (primeNat p ∧ p ∣ n) ∧
      ∀ q : Nat, (primeNat q ∧ q ∣ n) → q = p) := by
  constructor
  intro h
  obtain ⟨p,hp⟩ : ∃ p, primeNat p ∧ p ∣ n :=
    Stable.take (fun no => h (fun ⟨r,hr,_⟩ => no ⟨r,hr⟩))
  refine ⟨p,hp,?_⟩
  intro q hq
  apply Stable.take
  intro ne
  exact h (fun ⟨r,_,unique⟩ => ne ((unique q hq).trans (unique p hp).symm))

end Peanlib.Compare


