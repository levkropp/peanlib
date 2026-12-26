import InverseSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
theorem onePow (n : Nat) : Nat.pow 1 n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => change Nat.pow 1 n * 1 = 1; rw [ih]
theorem powPos (a n : Nat) (ha : 0<a) : 0 < Nat.pow a n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih =>
    change 0 < Nat.pow a n * a
    exact Nat.mul_pos ih ha
theorem intPosOfNat {a : Nat} (h : 0<a) : 0 < Int.ofNat a := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ a => exact intNatPos a
def ppow (p n : Nat) : Rat :=
  ⟨Int.ofNat (Nat.pow p n),Nat.pow 1 n,fun e=>Nat.noConfusion ((onePow n).symm.trans e),
    Eq.mpr (congrArg (Nat.Coprime (Nat.pow p n)) (onePow n)) (gcdOne _)⟩
theorem zeroSub (n : Nat) : Int.ofNat 0 - Int.ofNat n = -(Int.ofNat n) :=
  (negSubSwap n 0).symm.trans (congrArg Int.neg (intOfNatSubZero n))
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.ppow
#print axioms Peanlib.RatValuation.powPos
#print axioms Peanlib.RatValuation.zeroSub
