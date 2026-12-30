import PowOrderResidual
namespace Peanlib.CloudScalarSigns
open Peanlib.CloudNatCastMapPrime Peanlib.CloudPowOrder Peanlib.CloudPowOrderResidual
universe u
set_option linter.unusedSectionVars false
section Nat
variable {M:Type u} [AddMonoid M] [Preorder M]
theorem leftNonneg [AddLeftMono M] {a:M} (ha:0≤a) : ∀ n:Nat, 0≤n • a := by
  intro n
  have H := addExponentMono ha (Nat.zero_le n)
  change (0:Nat) • a≤n • a at H
  rwa [zero_nsmul] at H
theorem leftNonpos [AddLeftMono M] {a:M} (ha:a≤0) (n:Nat) : n • a≤0 := by
  have H := addExponentAnti ha (Nat.zero_le n)
  change n • a≤(0:Nat) • a at H
  rwa [zero_nsmul] at H
theorem leftNeg [AddLeftMono M] {a:M} {n:Nat} (ha:a<0) (hn:n≠0) : n • a<0 := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    rw [nsmulSuccLeftCF]
    have H := add_le_add_right (leftNonpos ha.le n) a
    rw [add_zero] at H
    exact lt_of_le_of_lt H ha
theorem leftPos [AddLeftMono M] {a:M} (ha:0<a) {n:Nat} (hn:n≠0) : 0<n • a := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    rw [nsmulSuccLeftCF]
    have H := add_le_add_right (leftNonneg ha.le n) a
    rw [add_zero] at H
    exact lt_of_lt_of_le ha H
theorem rightNonneg [AddRightMono M] {x:M} (hx:0≤x) : ∀ {n:Nat}, 0≤n • x := by
  intro n
  refine propagate (fun k=>0≤k • x) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k h
    rw [nsmulSuccLeftCF]
    have H := add_le_add_left hx (k • x)
    rw [zero_add] at H
    exact le_trans h H
theorem rightNonpos [AddRightMono M] {x:M} (hx:x≤0) {n:Nat} : n • x≤0 := by
  refine propagate (fun k=>k • x≤0) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k h
    rw [nsmulSuccLeftCF]
    have H := add_le_add_left hx (k • x)
    rw [zero_add] at H
    exact le_trans H h
theorem rightNeg [AddRightMono M] {n:Nat} {x:M} (hn:0<n) (h:x<0) : n • x<0 := by
  cases n with
  | zero=>exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n=>
    rw [succ_nsmul]
    have H := add_le_add_left (rightNonpos h.le (n:=n)) x
    rw [zero_add] at H
    exact lt_of_le_of_lt H h
end Nat
section Int
private theorem natCastZpowCF {G:Type u} [DivInvMonoid G] (a:G) (n:Nat) : a^(n:Int)=a^n := by
  refine propagate (fun k=>a^(k:Int)=a^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' a).trans (pow_zero a).symm
  · intro k h
    exact (DivInvMonoid.zpow_succ' k a).trans ((congrArg (fun x=>x*a) h).trans (pow_succ a k).symm)
variable {G:Type u} [DivInvMonoid G] [Preorder G] [MulLeftMono G]
theorem zpowNonneg {x:G} (h:1≤x) {n:Int} (hn:0≤n) : 1≤x^n := by
  cases n with
  | ofNat k =>
    change 1≤x^(k:Int)
    rw [natCastZpowCF]
    exact oneLeLeft h k
  | negSucc k =>
    change Int.NonNeg (Int.negSucc k) at hn
    cases hn
theorem zpowPositive {x:G} (h:1<x) {n:Int} (hn:0<n) : 1<x^n := by
  cases n with
  | ofNat k =>
    change 1<x^(k:Int)
    rw [natCastZpowCF]
    apply gtOneLeftCF h
    intro e; subst k
    change Int.NonNeg (Int.negSucc 0) at hn
    cases hn
  | negSucc k =>
    change Int.NonNeg (Int.negSucc (k+1)) at hn
    cases hn
end Int
end Peanlib.CloudScalarSigns
