import InverseSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem invExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (q : Rat), R p (rinv q) = -(R p q) := by
  intro p _hp q
  unfold rinv
  split
  · change Int.ofNat (V p (Int.neg (Int.ofNat q.den)).natAbs) - Int.ofNat (V p q.num.natAbs) = -(Int.ofNat (V p q.num.natAbs) - Int.ofNat (V p q.den))
    rw [absNeg]
    exact (negSubSwap _ _).symm
  · rename_i hn
    split
    · change Int.ofNat (V p q.den) - Int.ofNat (V p q.num.natAbs) = -(Int.ofNat (V p q.num.natAbs) - Int.ofNat (V p q.den))
      exact (negSubSwap _ _).symm
    · rename_i hp
      have ez : q.num.natAbs = 0 := by
        cases e : q.num with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ n => exact False.elim (hp (Eq.mpr (congrArg (fun z : Int => 0<z) e) (intNatPos n)))
        | negSucc n => exact False.elim (hn (Eq.mpr (congrArg (fun z : Int => z<0) e) (intNegative n)))
      have ed : q.den=1 := zeroDen q ez
      have h := Peanlib.Structural.original p
      have h0 : V p 0=0 := h.1
      have h1 : V p 1=0 := h.2
      change Int.ofNat (V p q.num.natAbs) - Int.ofNat (V p q.den) = -(Int.ofNat (V p q.num.natAbs) - Int.ofNat (V p q.den))
      rw [ez,ed,h0,h1]
      rfl
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.invExact
