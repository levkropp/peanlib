import NATriValSupport
namespace NormAddPA.RatValuation
open NormAddPA.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem addEqMinExact : ∀ {p : Nat} [_hp : Fact (NormAddPA.MathlibView.prime p)] {q r : Rat}, radd addCert q r≠rint 0 → q≠rint 0 → r≠rint 0 → R p q ≠ R p r → R p (radd addCert q r) = min (R p q) (R p r) := by
  intro p hp q r hqr hq hr hval
  have hPrime := (NormAddPA.MathlibView.primeIff p).mpr hp.out
  let x := q.num * Int.ofNat (addBD q r)
  let y := r.num * Int.ofNat (addAD q r)
  let d := addDen q r
  have h := addCoords p hPrime q r hq hr hqr
  change x≠0 ∧ y≠0 ∧ x+y≠0 ∧ Int.ofNat (V p x.natAbs)-Int.ofNat (V p d)=R p q ∧ Int.ofNat (V p y.natAbs)-Int.ofNat (V p d)=R p r ∧ Int.ofNat (V p (x+y).natAbs)-Int.ofNat (V p d)=R p (radd addCert q r) at h
  obtain ⟨hx,hy,hz,hX,hY,hZ⟩ := h
  have hne : V p x.natAbs≠V p y.natAbs := by
    intro e
    apply hval
    rw [←hX,←hY,e]
  have rel : tri x.natAbs y.natAbs (x+y).natAbs := absAddRel x y
  rw [←hZ,←hX,←hY]
  cases Nat.le_total (V p x.natAbs) (V p y.natAbs) with
  | inl le =>
    have e := triMinLeft p x.natAbs y.natAbs (x+y).natAbs hPrime (absNonzero hx) (absNonzero hy) (absNonzero hz) rel le hne
    have hle := (diffLeSame (V p x.natAbs) (V p y.natAbs) (V p d)).mpr le
    rw [Int.min_def,if_pos hle,e]
  | inr le =>
    have e := triMinLeft p y.natAbs x.natAbs (x+y).natAbs hPrime (absNonzero hy) (absNonzero hx) (absNonzero hz) (triSwap _ _ _ rel) le (fun e => hne e.symm)
    have hnl : ¬ (Int.ofNat (V p x.natAbs)-Int.ofNat (V p d) ≤ Int.ofNat (V p y.natAbs)-Int.ofNat (V p d)) := fun h => hne (Nat.le_antisymm ((diffLeSame _ _ _).mp h) le)
    rw [Int.min_def,if_neg hnl,e]
theorem addOfLtExact : ∀ {p : Nat} [_hp : Fact (NormAddPA.MathlibView.prime p)] {q r : Rat}, radd addCert q r≠rint 0 → q≠rint 0 → r≠rint 0 → R p q < R p r → R p (radd addCert q r) = R p q := by
  intro p hp q r hqr hq hr h
  have e := addEqMinExact hqr hq hr (intLtNe _ _ h)
  rw [Int.min_def, if_pos (intLtLe _ _ h)] at e
  exact e
theorem ltAddExact : ∀ {p : Nat} [_hp : Fact (NormAddPA.MathlibView.prime p)] {q r₁ r₂ : Rat}, radd addCert r₁ r₂≠rint 0 → R p q<R p r₁ → R p q<R p r₂ → R p q<R p (radd addCert r₁ r₂) := by
  intro p hp q r s hrs h1 h2
  have e := addMinExact (p := p) hrs
  by_cases h : R p r≤R p s
  · rw [Int.min_def,if_pos h] at e
    exact signedLtLe _ _ _ h1 e
  · rw [Int.min_def,if_neg h] at e
    exact signedLtLe _ _ _ h2 e
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.addEqMinExact
#print axioms NormAddPA.RatValuation.addOfLtExact
#print axioms NormAddPA.RatValuation.ltAddExact
