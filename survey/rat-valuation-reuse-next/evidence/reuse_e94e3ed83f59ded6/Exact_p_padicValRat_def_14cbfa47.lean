import RatValSupport
open Peanlib.Compare Peanlib.RatValuation
namespace Peanlib.RatValuation
theorem p_padicValRat_def_14cbfa47 : ∀ (p : Nat) (q : Rat), R p q = Int.ofNat (I p q.num) - Int.ofNat (V p q.den) := by
  intro p q
  have hn : V p q.num.natAbs = V p q.num.natAbs := Peanlib.Structural.original p q.num.natAbs
  have hd : V p q.den = V p q.den := Peanlib.Structural.original p q.den
  exact (congrArg (fun x : Nat => Int.ofNat x - Int.ofNat (V p q.den)) hn).trans
    (congrArg (fun y : Nat => Int.ofNat (V p q.num.natAbs) - Int.ofNat y) hd)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.p_padicValRat_def_14cbfa47
