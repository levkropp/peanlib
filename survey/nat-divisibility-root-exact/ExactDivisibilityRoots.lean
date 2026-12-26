import RootRoundingSupport
namespace RootExtract.NatRoots
open RootExtract.ScopeListSum RootExtract.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem floorRoot_zero_right (n:Nat) : floorRootCF n 0=0 := (floorZeroIff n 0).mpr (.inr rfl)
theorem floorRoot_one_left (a:Nat) : floorRootCF 1 a=a := by
  by_cases ha:a=0
  · subst a;exact floorRoot_zero_right 1
  · apply pCountEqual _ _ (floorNonzero 1 a (by decide) ha) ha
    intro p
    exact (floorCount 1 a p (by decide) ha).trans (floorOne (pCount a p))
theorem floorRoot_one_right {n:Nat} (hn:n≠0) : floorRootCF n 1=1 := by
  apply pCountEqual _ _ (floorNonzero n 1 hn (by decide)) (by decide)
  intro p
  rw [floorCount n 1 p hn (by decide),countOne,floorZero n (nPosNe n hn)]
theorem floorRoot_pow_self {n:Nat} (hn:n≠0) (a:Nat) : floorRootCF n (Nat.pow a n)=a := by
  by_cases ha:a=0
  · subst a; rw [(show Nat.pow 0 n=0 from Nat.zero_pow (nPosNe n hn))];exact floorRoot_zero_right n
  · have hp := nonzeroPow a n ha
    apply pCountEqual _ _ (floorNonzero n _ hn hp) ha
    intro p
    have ep:pCount (Nat.pow a n) p=n*pCount a p:=certCountPow a p n ha
    rw [floorCount n _ p hn hp,ep,floorExactMul n _ (nPosNe n hn)]
theorem floorRoot_ne_zero {a n:Nat} : floorRootCF n a≠0 ↔ n≠0∧a≠0 := floorNE n a
theorem floorRoot_eq_zero {a n:Nat} : floorRootCF n a=0 ↔ n=0∨a=0 := floorZeroIff n a
theorem ceilRoot_zero_right (n:Nat) : ceilRootCF n 0=0 := (ceilZeroIff n 0).mpr (.inr rfl)
theorem ceilRoot_one_left (a:Nat) : ceilRootCF 1 a=a := by
  by_cases ha:a=0
  · subst a;exact ceilRoot_zero_right 1
  · apply pCountEqual _ _ (ceilNonzero 1 a (by decide) ha) ha
    intro p
    exact (ceilCount 1 a p (by decide) ha).trans (ceilOne (pCount a p))
theorem ceilRoot_one_right {n:Nat} (hn:n≠0) : ceilRootCF n 1=1 := by
  apply pCountEqual _ _ (ceilNonzero n 1 hn (by decide)) (by decide)
  intro p
  rw [ceilCount n 1 p hn (by decide),countOne,ceilZero n (nPosNe n hn)]
theorem ceilRoot_pow_self {n:Nat} (hn:n≠0) (a:Nat) : ceilRootCF n (Nat.pow a n)=a := by
  by_cases ha:a=0
  · subst a; rw [(show Nat.pow 0 n=0 from Nat.zero_pow (nPosNe n hn))];exact ceilRoot_zero_right n
  · have hp := nonzeroPow a n ha
    apply pCountEqual _ _ (ceilNonzero n _ hn hp) ha
    intro p
    have ep:pCount (Nat.pow a n) p=n*pCount a p:=certCountPow a p n ha
    rw [ceilCount n _ p hn hp,ep,ceilExactMul n _ (nPosNe n hn)]
theorem ceilRoot_ne_zero {a n:Nat} : ceilRootCF n a≠0 ↔ n≠0∧a≠0 := ceilNE n a
theorem ceilRoot_eq_zero {a n:Nat} : ceilRootCF n a=0 ↔ n=0∨a=0 := ceilZeroIff n a
theorem pow_dvd_iff_dvd_floorRoot {a b n:Nat} : Nat.pow a n∣b ↔ a∣floorRootCF n b := by
  by_cases hn:n=0
  · subst n
    change (1:Nat)∣b ↔ a∣floorRootCF 0 b
    rw [(floorZeroIff 0 b).mpr (.inl rfl)]
    exact ⟨fun _=>dvdToZero _,fun _=>⟨b,(Nat.one_mul _).symm⟩⟩
  · by_cases hb:b=0
    · subst b;rw [floorRoot_zero_right];exact ⟨fun _=>dvdToZero _,fun _=>dvdToZero _⟩
    · by_cases ha:a=0
      · subst a
        rw [(show Nat.pow 0 n=0 from Nat.zero_pow (nPosNe n hn))]
        exact ⟨fun ⟨k,e⟩=>False.elim (hb (e.trans (Nat.zero_mul _))),fun ⟨k,e⟩=>False.elim ((floorNonzero n b hn hb) (e.trans (Nat.zero_mul _)))⟩
      · have hp := nonzeroPow a n ha
        have hf := floorNonzero n b hn hb
        constructor
        · intro h
          apply (pCountDvdIff _ _ ha hf).mpr
          intro p
          have H := (pCountDvdIff _ _ hp hb).mp h p
          have ep:pCount (Nat.pow a n) p=n*pCount a p:=certCountPow a p n ha
          rw [ep] at H
          rw [floorCount n b p hn hb]
          exact (roundingPA (pCount b p) n (pCount a p) (nPosNe n hn)).1.mpr H
        · intro h
          apply (pCountDvdIff _ _ hp hb).mpr
          intro p
          have H := (pCountDvdIff _ _ ha hf).mp h p
          rw [floorCount n b p hn hb] at H
          have ep:pCount (Nat.pow a n) p=n*pCount a p:=certCountPow a p n ha
          rw [ep]
          exact (roundingPA (pCount b p) n (pCount a p) (nPosNe n hn)).1.mp H
theorem floorRoot_pow_dvd {a n:Nat} : Nat.pow (floorRootCF n a) n∣a :=
  pow_dvd_iff_dvd_floorRoot.mpr (dvdSelf _)
theorem dvd_pow_iff_ceilRoot_dvd {a b n:Nat} (hn:n≠0) : a∣Nat.pow b n ↔ ceilRootCF n a∣b := by
  by_cases hb:b=0
  · subst b;rw [(show Nat.pow 0 n=0 from Nat.zero_pow (nPosNe n hn))]
    exact ⟨fun _=>dvdToZero _,fun _=>dvdToZero _⟩
  · by_cases ha:a=0
    · subst a
      rw [ceilRoot_zero_right]
      exact ⟨fun ⟨k,e⟩=>False.elim ((nonzeroPow b n hb) (e.trans (Nat.zero_mul _))),fun ⟨k,e⟩=>False.elim (hb (e.trans (Nat.zero_mul _)))⟩
    · have hp := nonzeroPow b n hb
      have hc := ceilNonzero n a hn ha
      constructor
      · intro h
        apply (pCountDvdIff _ _ hc hb).mpr
        intro p
        have H := (pCountDvdIff _ _ ha hp).mp h p
        have ep:pCount (Nat.pow b n) p=n*pCount b p:=certCountPow b p n hb
        rw [ep] at H
        rw [ceilCount n a p hn ha]
        exact (roundingPA (pCount a p) n (pCount b p) (nPosNe n hn)).2.mpr H
      · intro h
        apply (pCountDvdIff _ _ ha hp).mpr
        intro p
        have H := (pCountDvdIff _ _ hc hb).mp h p
        rw [ceilCount n a p hn ha] at H
        have ep:pCount (Nat.pow b n) p=n*pCount b p:=certCountPow b p n hb
        rw [ep]
        exact (roundingPA (pCount a p) n (pCount b p) (nPosNe n hn)).2.mp H
theorem dvd_ceilRoot_pow {a n:Nat} (hn:n≠0) : a∣Nat.pow (ceilRootCF n a) n :=
  (dvd_pow_iff_ceilRoot_dvd hn).mpr (dvdSelf _)
end RootExtract.NatRoots
#print axioms RootExtract.NatRoots.floorRoot_zero_right
#print axioms RootExtract.NatRoots.floorRoot_one_left
#print axioms RootExtract.NatRoots.floorRoot_one_right
#print axioms RootExtract.NatRoots.floorRoot_pow_self
#print axioms RootExtract.NatRoots.floorRoot_ne_zero
#print axioms RootExtract.NatRoots.floorRoot_eq_zero
#print axioms RootExtract.NatRoots.ceilRoot_zero_right
#print axioms RootExtract.NatRoots.ceilRoot_one_left
#print axioms RootExtract.NatRoots.ceilRoot_one_right
#print axioms RootExtract.NatRoots.ceilRoot_pow_self
#print axioms RootExtract.NatRoots.ceilRoot_ne_zero
#print axioms RootExtract.NatRoots.ceilRoot_eq_zero
#print axioms RootExtract.NatRoots.pow_dvd_iff_dvd_floorRoot
#print axioms RootExtract.NatRoots.floorRoot_pow_dvd
#print axioms RootExtract.NatRoots.dvd_pow_iff_ceilRoot_dvd
#print axioms RootExtract.NatRoots.dvd_ceilRoot_pow
