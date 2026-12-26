import InverseSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
theorem absPow (a : Int) (n : Nat) : (Int.pow a n).natAbs = Nat.pow a.natAbs n := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if n % 2 = 0 then Int.ofNat (Nat.pow (a+1) n) else -Int.ofNat (Nat.pow (a+1) n)).natAbs = Nat.pow (a+1) n
    split
    · rfl
    · exact absNegOfNat _
theorem subNatAdd (b x : Nat) : Int.ofNat (b+x)-Int.ofNat b = Int.ofNat x := by
  rw [natSub]
  unfold Int.subNatNat
  have h : b ≤ b+x := Nat.le.intro rfl
  rw [subZero h, undo]
theorem subNatAddRev (b x : Nat) : Int.ofNat b-Int.ofNat (b+x) = -(Int.ofNat x) := by
  exact (negSubSwap (b+x) b).symm.trans (congrArg Int.neg (subNatAdd b x))
theorem natNegMul (k x : Nat) : Int.ofNat k * -(Int.ofNat x) = -(Int.ofNat (k*x)) := by
  cases x with
  | zero => change Int.ofNat (k*0) = -(Int.ofNat (k*0)); rw [Nat.mul_zero]; rfl
  | succ x => rfl
theorem mulSub (k a b : Nat) : Int.ofNat (k*a)-Int.ofNat (k*b) = Int.ofNat k * (Int.ofNat a-Int.ofNat b) := by
  cases Nat.le_total b a with
  | inl h =>
    obtain ⟨x,e⟩ := Nat.le.dest h
    subst a
    rw [Nat.mul_add,subNatAdd,subNatAdd]
    rfl
  | inr h =>
    obtain ⟨x,e⟩ := Nat.le.dest h
    subst b
    rw [Nat.mul_add,subNatAddRev,subNatAddRev,natNegMul]
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.absPow
#print axioms Peanlib.RatValuation.mulSub
