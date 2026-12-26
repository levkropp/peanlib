import NAExactAddMin
namespace NormAddPA.RatValuation
open NormAddPA.Compare
open NormAddKernel.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def tri (a b c : Nat) := a+b=c ∨ a+c=b ∨ b+c=a
theorem triSwap (a b c : Nat) (h : tri a b c) : tri b a c := by
  exact h.elim (fun e => .inl ((Nat.add_comm b a).trans e)) (fun e => e.elim (fun f => .inr (.inr f)) (fun f => .inr (.inl f)))
theorem triRotate (a b c : Nat) (h : tri a b c) : tri b c a := by
  exact h.elim (fun e => .inr (.inl ((Nat.add_comm b a).trans e))) (fun e => e.elim (fun f => .inr (.inr ((Nat.add_comm c a).trans f))) Or.inl)
theorem triLower (p a b c k : Nat) (hp : primeNat p) (ha : a≠0) (hb : b≠0) (hc : c≠0) (rel : tri a b c) (h1 : k≤V p a) (h2 : k≤V p b) : k≤V p c := by
  have h := NormAddPA.Structural.original p a b c k hp ha hb hc h1 h2
  exact rel.elim h.1 (fun r => r.elim h.2.1 h.2.2)
theorem triMinLeft (p a b c : Nat) (hp : primeNat p) (ha : a≠0) (hb : b≠0) (hc : c≠0) (rel : tri a b c) (hle : V p a≤V p b) (hne : V p a≠V p b) : V p c=V p a := by
  have low := triLower p a b c (V p a) hp ha hb hc rel (Nat.le_refl _) hle
  have high : V p c≤V p a := Nat.le_of_not_gt (fun h => Nat.not_succ_le_self _ (triLower p b c a (V p a+1) hp hb hc ha (triRotate _ _ _ rel) (Nat.lt_of_le_of_ne hle hne) h))
  exact Nat.le_antisymm high low
theorem addCoords (p : Nat) (hp : primeNat p) (q r : Rat) (hq : q≠rint 0) (hr : r≠rint 0) (hqr : radd addCert q r≠rint 0) :
    let x := q.num * Int.ofNat (addBD q r)
    let y := r.num * Int.ofNat (addAD q r)
    let d := addDen q r
    x≠0 ∧ y≠0 ∧ x+y≠0 ∧
    Int.ofNat (V p x.natAbs)-Int.ofNat (V p d)=R p q ∧
    Int.ofNat (V p y.natAbs)-Int.ofNat (V p d)=R p r ∧
    Int.ofNat (V p (x+y).natAbs)-Int.ofNat (V p d)=R p (radd addCert q r) := by
  dsimp only
  let x := q.num * Int.ofNat (addBD q r)
  let y := r.num * Int.ofNat (addAD q r)
  let d := addDen q r
  have hqn : q.num≠0 := fun e => numeratorNonzero q hq ((absZero _).mpr e)
  have hrn : r.num≠0 := fun e => numeratorNonzero r hr ((absZero _).mpr e)
  have hBD : addBD q r≠0 := nonzeroOfPos (addBDPos q r)
  have hAD : addAD q r≠0 := nonzeroOfPos (addADPos q r)
  have hx : x≠0 := scaledNumNonzero q.num _ hqn hBD
  have hy : y≠0 := scaledNumNonzero r.num _ hrn hAD
  have hz : x+y≠0 := addNumNonzero q r hqr
  have hX : Int.ofNat (V p x.natAbs)-Int.ofNat (V p d)=R p q := by
    change Int.ofNat (V p x.natAbs)-Int.ofNat (V p (addDen q r))=R p q
    rw [addDenEq]
    exact scaledVal p hp q hq _ hBD
  have hY : Int.ofNat (V p y.natAbs)-Int.ofNat (V p d)=R p r := by
    change Int.ofNat (V p y.natAbs)-Int.ofNat (V p (addAD q r*r.den))=R p r
    rw [Nat.mul_comm (addAD q r) r.den]
    exact scaledVal p hp r hr _ hAD
  have hZ : R p (radd addCert q r)=Int.ofNat (V p (x+y).natAbs)-Int.ofNat (V p d) := by
    rw [addReducedNorm]
    exact normVal p hp (x+y) d hz (addDenNe q r)
  exact ⟨hx,hy,hz,hX,hY,hZ.symm⟩
theorem rawLt (a b c d : Nat) : value a b < value c d ↔ a+d < b+c := by
  have e : value (a+1) (b+0) = value a b + (1:Int) := (NormAddKernel.Analysis.Difference.add a b 1 0).trans (congrArg (value a b+·) (pos 1))
  constructor
  · intro h
    have h' := (NormAddKernel.Analysis.Difference.le (a+1) (b+0) c d).mp (Eq.mpr (congrArg (·≤value c d) e) h)
    rw [Nat.add_zero,Nat.add_right_comm a 1 d] at h'
    exact h'
  · intro h
    have h' : (a+1)+d≤(b+0)+c := by rw [Nat.add_zero,Nat.add_right_comm a 1 d]; exact h
    exact Eq.mp (congrArg (·≤value c d) e) ((NormAddKernel.Analysis.Difference.le _ _ _ _).mpr h')
theorem intLtLe (a b : Int) (h : a<b) : a≤b := by
  have h' := (rawLt _ _ _ _).mp (Eq.mpr (congrArg₂ (·<·) (decode a) (decode b)) h)
  exact Eq.mp (congrArg₂ (·≤·) (decode a) (decode b)) ((NormAddKernel.Analysis.Difference.le _ _ _ _).mpr (Nat.le_of_lt h'))
theorem intLtNe (a b : Int) (h : a<b) : a≠b := by
  intro e
  subst b
  have h' := (rawLt _ _ _ _).mp (Eq.mpr (congrArg₂ (·<·) (decode a) (decode a)) h)
  rw [Nat.add_comm (ineg a) (ipos a)] at h'
  exact Nat.lt_irrefl _ h'
theorem signedLeTrans (a b c : Int) (h1 : a≤b) (h2 : b≤c) : a≤c := by
  have k1 := (NormAddKernel.Analysis.Difference.le _ _ _ _).mp (Eq.mpr (congrArg₂ (·≤·) (decode a) (decode b)) h1)
  have k2 := (NormAddKernel.Analysis.Difference.le _ _ _ _).mp (Eq.mpr (congrArg₂ (·≤·) (decode b) (decode c)) h2)
  have hsum : (ipos a+ineg b)+(ipos b+ineg c)≤(ineg a+ipos b)+(ineg b+ipos c) := Nat.add_le_add k1 k2
  have eL : (ipos a+ineg b)+(ipos b+ineg c)=(ipos a+ineg c)+(ineg b+ipos b) := by
    rw [Nat.add_comm (ipos b) (ineg c), Nat.add_add_add_comm]
  have eR : (ineg a+ipos b)+(ineg b+ipos c)=(ineg a+ipos c)+(ineg b+ipos b) := by
    rw [Nat.add_comm (ineg b) (ipos c), Nat.add_add_add_comm, Nat.add_comm (ipos b) (ineg b)]
  rw [eL,eR] at hsum
  exact Eq.mp (congrArg₂ (·≤·) (decode a) (decode c)) ((NormAddKernel.Analysis.Difference.le _ _ _ _).mpr ((addLeCancel _ _ _).mp hsum))
theorem signedLtLe (a b c : Int) (h1:a<b) (h2:b≤c) : a<c := signedLeTrans (a+1) b c h1 h2
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.triMinLeft
#print axioms NormAddPA.RatValuation.addCoords
#print axioms NormAddPA.RatValuation.intLtLe
#print axioms NormAddPA.RatValuation.intLtNe
#print axioms NormAddPA.RatValuation.signedLtLe
