import NatDivisibilityRootSupport
import RootRoundingReplay
namespace RootExtract.NatRoots
open RootExtract.Compare RootExtract.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def ceilQ (e n:Nat) := (e+n-1)/n
theorem succPredCF (x:Nat) (hp:0<x) : (x-1).succ=x := by cases x with | zero=>exact False.elim (Nat.not_lt_zero _ hp) | succ x=>rfl
theorem roundingPA (e n k:Nat) (hn:0<n) : (k≤e/n ↔ n*k≤e) ∧ (ceilQ e n≤k ↔ e≤n*k) := by
  let t:=e+n-1
  let q:=e/n
  let z:=ceilQ e n
  have pos:0<e+n := by
    have h:=Nat.add_lt_add_left hn e
    rw [Nat.add_zero] at h
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have et:t.succ=e+n:=succPredCF _ pos
  have H:=RootRoundingReplay.exportedNegative e n q t z ((nltIff 0 n).mpr hn) ((ndivIff e n q).mpr rfl) et ((ndivIff t n z).mpr rfl) k
  exact (nAndIff (nBiIff (nleIff k q) (nleIff (n*k) e)) (nBiIff (nleIff z k) (nleIff e (n*k)))).mp H
theorem mulLeCancel (n a b:Nat) (hn:0<n) (h:n*a≤n*b) : a≤b := by
  exact Nat.le_of_not_gt (fun e=>Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left e hn))
theorem floorExactMul (n k:Nat) (hn:0<n) : (n*k)/n=k := by
  have l := ((roundingPA (n*k) n k hn).1).mpr (Nat.le_refl _)
  have r := ((roundingPA (n*k) n ((n*k)/n) hn).1).mp (Nat.le_refl _)
  exact Nat.le_antisymm (mulLeCancel _ _ _ hn r) l
theorem ceilExactMul (n k:Nat) (hn:0<n) : ceilQ (n*k) n=k := by
  have l := ((roundingPA (n*k) n k hn).2).mpr (Nat.le_refl _)
  have r := ((roundingPA (n*k) n (ceilQ (n*k) n) hn).2).mp (Nat.le_refl _)
  exact Nat.le_antisymm l (mulLeCancel _ _ _ hn r)
theorem floorZero (n:Nat) (hn:0<n) : 0/n=0 :=
  (congrArg (·/n) (Nat.mul_zero n)).symm.trans (floorExactMul n 0 hn)
theorem ceilZero (n:Nat) (hn:0<n) : ceilQ 0 n=0 :=
  (congrArg (fun e=>ceilQ e n) (Nat.mul_zero n)).symm.trans (ceilExactMul n 0 hn)
theorem floorOne (k:Nat) : k/1=k := (congrArg (·/1) (Nat.one_mul k)).symm.trans (floorExactMul 1 k (Nat.succ_pos 0))
theorem ceilOne (k:Nat) : ceilQ k 1=k := (congrArg (fun e=>ceilQ e 1) (Nat.one_mul k)).symm.trans (ceilExactMul 1 k (Nat.succ_pos 0))
theorem floorCount (n a p:Nat) (hn:n≠0) (ha:a≠0) : pCount (floorRootCF n a) p = (pCount a p)/n := by
  unfold floorRootCF
  rw [if_neg (fun h=>h.elim hn ha)]
  exact transformedRootCount a (·/n) (floorZero n (nPosNe n hn)) p
theorem ceilCount (n a p:Nat) (hn:n≠0) (ha:a≠0) : pCount (ceilRootCF n a) p = ceilQ (pCount a p) n := by
  unfold ceilRootCF
  rw [if_neg (fun h=>h.elim hn ha)]
  exact transformedRootCount a (fun k=>ceilQ k n) (ceilZero n (nPosNe n hn)) p
theorem floorPositive (n a:Nat) (hn:n≠0) (ha:a≠0) : 0<floorRootCF n a := by
  unfold floorRootCF
  rw [if_neg (fun h=>h.elim hn ha)]
  exact powProductPos _ _ (fun p h=>certPrimeMember a p ((factorDedupMem p _).mp h))
theorem ceilPositive (n a:Nat) (hn:n≠0) (ha:a≠0) : 0<ceilRootCF n a := by
  unfold ceilRootCF
  rw [if_neg (fun h=>h.elim hn ha)]
  exact powProductPos _ _ (fun p h=>certPrimeMember a p ((factorDedupMem p _).mp h))
theorem floorNE (n a:Nat) : floorRootCF n a≠0 ↔ n≠0∧a≠0 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e;apply h;unfold floorRootCF;rw [if_pos (.inl e)]
    · intro e;apply h;unfold floorRootCF;rw [if_pos (.inr e)]
  · intro h;exact RootExtract.SquareDecomp.nonzeroNat _ (floorPositive _ _ h.1 h.2)
theorem ceilNE (n a:Nat) : ceilRootCF n a≠0 ↔ n≠0∧a≠0 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e;apply h;unfold ceilRootCF;rw [if_pos (.inl e)]
    · intro e;apply h;unfold ceilRootCF;rw [if_pos (.inr e)]
  · intro h;exact RootExtract.SquareDecomp.nonzeroNat _ (ceilPositive _ _ h.1 h.2)
theorem floorZeroIff (n a:Nat) : floorRootCF n a=0 ↔ n=0∨a=0 := by
  constructor
  · intro h
    by_cases hn:n=0
    · exact .inl hn
    · by_cases ha:a=0
      · exact .inr ha
      · exact False.elim ((floorNE n a).mpr ⟨hn,ha⟩ h)
  · intro h; exact Decidable.byContradiction (fun no=>h.elim ((floorNE n a).mp no).1 ((floorNE n a).mp no).2)
theorem ceilZeroIff (n a:Nat) : ceilRootCF n a=0 ↔ n=0∨a=0 := by
  constructor
  · intro h
    by_cases hn:n=0
    · exact .inl hn
    · by_cases ha:a=0
      · exact .inr ha
      · exact False.elim ((ceilNE n a).mpr ⟨hn,ha⟩ h)
  · intro h; exact Decidable.byContradiction (fun no=>h.elim ((ceilNE n a).mp no).1 ((ceilNE n a).mp no).2)
theorem floorNonzero (n a:Nat) (hn:n≠0) (ha:a≠0) : floorRootCF n a≠0 := (floorNE n a).mpr ⟨hn,ha⟩
theorem ceilNonzero (n a:Nat) (hn:n≠0) (ha:a≠0) : ceilRootCF n a≠0 := (ceilNE n a).mpr ⟨hn,ha⟩
theorem countOne (p:Nat) : pCount 1 p=0 := by change permCount p (cleanPrimeFactorsList 1)=0;rw [cleanFactorsOne];rfl
end RootExtract.NatRoots
#print axioms RootExtract.NatRoots.roundingPA
#print axioms RootExtract.NatRoots.floorCount
#print axioms RootExtract.NatRoots.ceilCount
#print axioms RootExtract.NatRoots.floorZeroIff
#print axioms RootExtract.NatRoots.ceilZeroIff
