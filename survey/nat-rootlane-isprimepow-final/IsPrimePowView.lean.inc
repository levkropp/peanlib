namespace Peanlib.MathlibView
open Peanlib.Compare
abbrev cleanGenericPrime (p : Nat) := p ≠ 0 ∧ ¬ unit p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b
abbrev cleanPrimePow (n : Nat) := ∃ p k : Nat, cleanGenericPrime p ∧ 0 < k ∧ Nat.pow p k = n

theorem genericToPrime (p : Nat) (h : cleanGenericPrime p) : prime p := by
  refine ⟨h.2.1,?_⟩
  intro a b e
  have hp : 0<p := Nat.zero_lt_of_ne_zero h.1
  have hd : p ∣ a * b := ⟨1,e.symm.trans (Nat.mul_one p).symm⟩
  cases h.2.2 a b hd with
  | inl da =>
    obtain ⟨q,ea⟩ := da
    have eq : p*(q*b)=p := (mulAssoc p q b).symm.trans ((congrArg (·*b) ea.symm).trans e.symm)
    have qb : q*b=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inr ⟨⟨b,q,(Nat.mul_comm b q).trans qb,qb⟩,rfl⟩
  | inr db =>
    obtain ⟨q,eb⟩ := db
    have eq : p*(q*a)=p := (mulAssoc p q a).symm.trans ((congrArg (·*a) eb.symm).trans ((Nat.mul_comm b a).trans e.symm))
    have qa : q*a=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inl ⟨⟨a,q,(Nat.mul_comm a q).trans qa,qa⟩,rfl⟩

theorem primeNatToGeneric (p : Nat) (h : primeNat p) : cleanGenericPrime p := by
  have hp := (primeIff p).mp h
  refine ⟨Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) h.1), hp.not_isUnit, ?_⟩
  intro a b hd
  have law := Peanlib.Checked.nat_prime_dvd_mul.exportedNegative p a b ((nPrimeIff p).mpr h)
  have forward := ((nBiIff (nDvdIff p (a*b)) (nOrIff (nDvdIff p a) (nDvdIff p b))).mp law).mp
  exact forward hd

theorem boundedPrimePowIff (n : Nat) : BoundedPrimePow n ↔ cleanPrimePow n := by
  constructor
  · rintro ⟨p,_,k,_,hp,hk,e⟩
    exact ⟨p,k,primeNatToGeneric p hp,hk,e.symm⟩
  · rintro ⟨p,k,hp,hk,e⟩
    have primeH := (primeIff p).mpr (genericToPrime p hp)
    have hne : p ≠ 1 := Nat.ne_of_gt primeH.1
    have pp := Peanlib.Checked.nat_mul_le_pow.exportedNegative p hne k n
      ((nPowerIff Peanlib.Checked.power_total.exportedNegative p k n).mpr e.symm)
    have hmul := (nleIff (p*k) n).mp pp
    have hpbound : p≤n := Nat.le_trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hk) hmul
    have hkbound : k≤n := Nat.le_trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (Nat.le_of_lt primeH.1)) hmul
    exact ⟨p,hpbound,k,hkbound,primeH,hk,e.symm⟩
end Peanlib.MathlibView

