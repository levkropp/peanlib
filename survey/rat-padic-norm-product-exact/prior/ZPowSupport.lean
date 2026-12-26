import ExactPow
import CoprimePowerSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem powPos (a n : Nat) (ha : 0<a) : 0 < Nat.pow a n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => change 0 < Nat.pow a n * a; exact Nat.mul_pos ih ha
theorem coprimePower (a b n : Nat) (h : Nat.Coprime a b) : Nat.Coprime (Nat.pow a n) (Nat.pow b n) := by
  cases n with
  | zero => exact gcdOne 1
  | succ n =>
    have e1 := Peanlib.Checked.CoprimePowBridge.original (n+1) a b (Nat.succ_pos n)
    have e2 := Peanlib.Checked.CoprimePowBridge.original (n+1) b (Nat.pow a (n+1)) (Nat.succ_pos n)
    exact coprimeSwap (e2.mpr (coprimeSwap (e1.mpr h)))
def rpow (q : Rat) (n : Nat) : Rat :=
  ⟨Int.pow q.num n,Nat.pow q.den n,fun e=>Nat.not_lt_zero _ (e ▸ powPos q.den n (Nat.pos_of_ne_zero q.den_nz)),
    Eq.mpr (congrArg (fun z => Nat.Coprime z (Nat.pow q.den n)) (absPow q.num n)) (coprimePower q.num.natAbs q.den n q.reduced)⟩
def rzpow (q : Rat) (i : Int) : Rat :=
  match i with
  | .ofNat n => rpow q n
  | .negSucc n => rinv (rpow q (n+1))
theorem valZero (p : Nat) (h : primeNat p) : V p 0=0 := by
  have e : V p (Nat.pow 0 2)=2*V p 0 := Peanlib.Structural.original p 0 2 h
  change V p 0=2*V p 0 at e
  have f : 2*V p 0=V p 0+V p 0 := by
    rw [Nat.mul_comm]
    change V p 0 * 1 + V p 0 = V p 0 + V p 0
    rw [Nat.mul_one]
  exact (readSub (e.trans f).symm).trans (subZero (Nat.le_refl _))
theorem valOne (p : Nat) (h : primeNat p) : V p 1=0 := by
  have e : V p 1=0*V p 0 := Peanlib.Structural.original p 0 0 h
  exact e.trans (Nat.zero_mul _)
theorem invPrime (p : Nat) (h : primeNat p) (q : Rat) : R p (rinv q) = -(R p q) := by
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
      have h0 := valZero p h
      have h1 := valOne p h
      change Int.ofNat (V p q.num.natAbs) - Int.ofNat (V p q.den) = -(Int.ofNat (V p q.num.natAbs) - Int.ofNat (V p q.den))
      rw [ez,ed,h0,h1]
      rfl
theorem negSuccMul (n : Nat) (z : Int) : -(Int.ofNat (n+1)*z)=Int.negSucc n*z := by
  cases z with
  | ofNat z => rfl
  | negSucc z =>
    change -(-(Int.ofNat ((n+1)*(z+1)))) = Int.ofNat ((n+1)*(z+1))
    exact Int.neg_neg _
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.coprimePower
#print axioms Peanlib.RatValuation.rpow
#print axioms Peanlib.RatValuation.rzpow
#print axioms Peanlib.RatValuation.invPrime
#print axioms Peanlib.RatValuation.negSuccMul
