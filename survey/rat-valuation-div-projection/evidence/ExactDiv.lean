import ExactMul
namespace Peanlib.RatValuation
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem invNonzero (p : Nat) (q : Rat) (hq : q ≠ rint 0) : rinv q ≠ rint 0 ∧ R p (rinv q) = -(R p q) := by
  unfold rinv
  split
  · constructor
    · intro e
      have en := congrArg (fun r : Rat => r.num.natAbs) e
      change (Int.neg (Int.ofNat q.den)).natAbs = 0 at en
      exact q.den_nz ((absNegOfNat q.den).symm.trans en)
    · change Int.ofNat (V p (Int.neg (Int.ofNat q.den)).natAbs)-Int.ofNat (V p q.num.natAbs) = -(Int.ofNat (V p q.num.natAbs)-Int.ofNat (V p q.den))
      rw [absNeg]
      exact (negSubSwap _ _).symm
  · rename_i hn
    split
    · constructor
      · intro e
        have en := congrArg (fun r : Rat => r.num.natAbs) e
        exact q.den_nz en
      · exact (negSubSwap _ _).symm
    · rename_i hp
      have ez : q.num.natAbs = 0 := by
        cases e : q.num with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ n => exact False.elim (hp (Eq.mpr (congrArg (fun z : Int => 0<z) e) (intNatPos n)))
        | negSucc n => exact False.elim (hn (Eq.mpr (congrArg (fun z : Int => z<0) e) (intNegative n)))
      exact False.elim (numeratorNonzero q hq ez)
theorem divExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] {q r : Rat}, q ≠ rint 0 → r ≠ rint 0 → Int.ofNat (V p (mn q (rinv r)).natAbs) - Int.ofNat (V p (md q (rinv r))) = R p q - R p r := by
  intro p hp q r hq hr
  have h := invNonzero p r hr
  calc
    Int.ofNat (V p (mn q (rinv r)).natAbs) - Int.ofNat (V p (md q (rinv r))) = R p q + R p (rinv r) := mulExact hq h.1
    _ = R p q - R p r := congrArg (R p q + ·) h.2
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.divExact
