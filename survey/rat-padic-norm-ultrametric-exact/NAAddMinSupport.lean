import NAExactAddLE
namespace NormAddPA.RatValuation
open NormAddPA.Compare
open NormAddKernel.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem gcdComm (a b : Nat) : Nat.gcd a b=Nat.gcd b a := by
  have h := gcdGreatest a b
  have k := gcdGreatest b a
  exact dvdEqual (k.2.2 _ h.2.1 h.1) (h.2.2 _ k.2.1 k.1)
theorem intAddComm (a b : Int) : a+b=b+a := by
  calc
    a+b = value (ipos a) (ineg a)+value (ipos b) (ineg b) := congrArg₂ Int.add (decode a).symm (decode b).symm
    _ = value (ipos a+ipos b) (ineg a+ineg b) := (NormAddKernel.Analysis.Difference.add _ _ _ _).symm
    _ = value (ipos b+ipos a) (ineg b+ineg a) := congrArg₂ value (Nat.add_comm _ _) (Nat.add_comm _ _)
    _ = value (ipos b) (ineg b)+value (ipos a) (ineg a) := NormAddKernel.Analysis.Difference.add _ _ _ _
    _ = b+a := congrArg₂ Int.add (decode b) (decode a)
theorem addCommRep (q r : Rat) : radd addCert q r=radd addCert r q := by
  have hG : addG q r=addG r q := gcdComm q.den r.den
  have hAD : addAD q r=addBD r q := congrArg (q.den/·) hG
  have hBD : addBD q r=addAD r q := congrArg (r.den/·) hG
  have hN : addNum q r=addNum r q := by
    unfold addNum
    rw [hAD,hBD]
    exact intAddComm _ _
  have hD : addDen q r=addDen r q := (addDenEq q r).trans ((Nat.mul_comm _ _).trans (congrArg (·*q.den) hBD))
  exact (addReducedNorm _ _ _).trans ((congrArg₂ normSigned hN hD).trans (addReducedNorm _ _ _).symm)
theorem signedLeTotal (a b : Int) : a≤b ∨ b≤a := by
  have h := Nat.le_total (ipos a+ineg b) (ineg a+ipos b)
  cases h with
  | inl h => exact .inl (Eq.mp (congrArg₂ (·≤·) (decode a) (decode b)) ((NormAddKernel.Analysis.Difference.le _ _ _ _).mpr h))
  | inr h =>
    have e : ipos b+ineg a≤ineg b+ipos a := by
      rw [Nat.add_comm (ipos b) (ineg a),Nat.add_comm (ineg b) (ipos a)]
      exact h
    exact .inr (Eq.mp (congrArg₂ (·≤·) (decode b) (decode a)) ((NormAddKernel.Analysis.Difference.le _ _ _ _).mpr e))
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.addCommRep
#print axioms NormAddPA.RatValuation.signedLeTotal
