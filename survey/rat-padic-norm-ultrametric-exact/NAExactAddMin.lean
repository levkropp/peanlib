import NAAddMinSupport
namespace NormAddPA.RatValuation
open NormAddPA.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem addMinExact : ∀ {p : Nat} [_hp : Fact (NormAddPA.MathlibView.prime p)] {q r : Rat}, radd addCert q r≠rint 0 → min (R p q) (R p r) ≤ R p (radd addCert q r) := by
  intro p hp q r hqr
  by_cases h : R p q ≤ R p r
  · rw [Int.min_def,if_pos h]
    exact addLEExact hqr h
  · have hrq : R p r ≤ R p q := (signedLeTotal (R p q) (R p r)).elim (fun e => False.elim (h e)) id
    have hc := addCommRep r q
    have hrqz : radd addCert r q≠rint 0 := fun e => hqr (hc.symm.trans e)
    rw [Int.min_def,if_neg h]
    exact Eq.mp (congrArg (fun z : Rat => R p r ≤ R p z) hc) (addLEExact hrqz hrq)
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.addMinExact
