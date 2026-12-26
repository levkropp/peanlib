import NAAddValSupport
namespace NormAddPA.RatValuation
open NormAddPA.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem scaledNumNonzero (a : Int) (t : Nat) (ha : a≠0) (ht : t≠0) : a*Int.ofNat t≠0 := by
  intro e
  have e' : a.natAbs*t=0 := (absMul a (Int.ofNat t)).symm.trans (congrArg Int.natAbs e)
  exact Nat.not_lt_zero _ (e' ▸ Nat.mul_pos (Nat.pos_of_ne_zero (absNonzero ha)) (Nat.pos_of_ne_zero ht))
theorem addLEExact : ∀ {p : Nat} [_hp : Fact (NormAddPA.MathlibView.prime p)] {q r : Rat}, radd addCert q r≠rint 0 → R p q ≤ R p r → R p q ≤ R p (radd addCert q r) := by
  intro p hp q r hqr h
  have hp' := (NormAddPA.MathlibView.primeIff p).mpr hp.out
  by_cases hqz : q.num.natAbs=0
  · have e : q=rint 0 := ratFields ((absZero _).mp hqz) (zeroDen q hqz)
    subst q
    rw [raddZeroLeft]
    exact h
  by_cases hrz : r.num.natAbs=0
  · have e : r=rint 0 := ratFields ((absZero _).mp hrz) (zeroDen r hrz)
    subst r
    exact Eq.mpr (congrArg (fun z : Rat => R p q ≤ R p z) (raddZeroRight q)) ((diffLeSame (V p q.num.natAbs) (V p q.num.natAbs) (V p q.den)).mpr (Nat.le_refl _))
  have hq : q≠rint 0 := fun e => hqz (congrArg (fun z : Rat => z.num.natAbs) e)
  have hr : r≠rint 0 := fun e => hrz (congrArg (fun z : Rat => z.num.natAbs) e)
  have hqn : q.num≠0 := fun e => hqz ((absZero _).mpr e)
  have hrn : r.num≠0 := fun e => hrz ((absZero _).mpr e)
  let x := q.num * Int.ofNat (addBD q r)
  let y := r.num * Int.ofNat (addAD q r)
  let d := addDen q r
  have hBD : addBD q r≠0 := nonzeroOfPos (addBDPos q r)
  have hAD : addAD q r≠0 := nonzeroOfPos (addADPos q r)
  have hx : x≠0 := scaledNumNonzero q.num _ hqn hBD
  have hy : y≠0 := scaledNumNonzero r.num _ hrn hAD
  have hz : x+y≠0 := addNumNonzero q r hqr
  have hX : Int.ofNat (V p x.natAbs)-Int.ofNat (V p d)=R p q := by
    change Int.ofNat (V p x.natAbs)-Int.ofNat (V p (addDen q r))=R p q
    rw [addDenEq]
    exact scaledVal p hp' q hq _ hBD
  have hY : Int.ofNat (V p y.natAbs)-Int.ofNat (V p d)=R p r := by
    change Int.ofNat (V p y.natAbs)-Int.ofNat (V p (addAD q r*r.den))=R p r
    rw [Nat.mul_comm (addAD q r) r.den]
    exact scaledVal p hp' r hr _ hAD
  have hZ : R p (radd addCert q r)=Int.ofNat (V p (x+y).natAbs)-Int.ofNat (V p d) := by
    rw [addReducedNorm]
    exact normVal p hp' (x+y) d hz (addDenNe q r)
  rw [←hX,←hY] at h
  rw [←hX,hZ]
  have hXY : V p x.natAbs≤V p y.natAbs := (diffLeSame _ _ _).mp h
  exact (diffLeSame _ _ _).mpr (valAddLower p hp' x y hx hy hz _ (Nat.le_refl _) hXY)
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.addLEExact
