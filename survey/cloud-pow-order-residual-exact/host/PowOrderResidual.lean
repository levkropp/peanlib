-- Independently stock-checked residual power proofs; coverage is listed by exact source gates.
import PowOrderPort
namespace Peanlib.CloudPowOrderResidual
open Peanlib.CloudNatCastMapPrime Peanlib.CloudPowOrder
universe u
set_option linter.unusedSectionVars false
-- Avoid axiom-bearing Mathlib pow_succ'. Actual checked PA finite
-- propagation proves the opposite-direction recurrence for all exponents.
theorem powSuccLeftCF {M : Type u} [Monoid M] (a : M) (n : Nat) :
    a^n.succ = a*a^n := by
  refine propagate (fun k => a^k.succ = a*a^k) ?_ ?_ n
  · rw [pow_succ,pow_zero,one_mul,mul_one]
  · intro k h
    calc
      a^k.succ.succ = a^k.succ*a := pow_succ a k.succ
      _ = (a*a^k)*a := congrArg (fun x => x*a) h
      _ = a*(a^k*a) := mul_assoc _ _ _
      _ = a*a^k.succ := congrArg (fun x=>a*x) (pow_succ a k).symm

section Preorder
variable {M : Type u} [Monoid M] [Preorder M]
theorem ltOneLeftCF [MulLeftMono M] {a : M} {n : Nat} (ha : a<1) (hn : n≠0) :
    a^n<1 := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [powSuccLeftCF]
    have h := mul_le_mul_right (leOneLeft (le_of_lt ha) n) a
    rw [mul_one] at h
    exact lt_of_le_of_lt h ha
theorem gtOneLeftCF [MulLeftMono M] {a : M} (ha : 1<a) {k : Nat} (hk : k≠0) :
    1<a^k := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    rw [powSuccLeftCF]
    have h := mul_le_mul_right (oneLeLeft (le_of_lt ha) k) a
    rw [mul_one] at h
    exact lt_of_lt_of_le ha h
theorem oneLeRightCF [MulRightMono M] {x : M} (hx : 1≤x) :
    ∀ {n : Nat}, 1≤x^n := by
  intro n
  refine propagate (fun k => 1≤x^k) ?_ ?_ n
  · exact (pow_zero _).ge
  · intro k h
    rw [powSuccLeftCF]
    have h' := mul_le_mul_left hx (x^k)
    rw [one_mul] at h'
    exact le_trans h h'
theorem leOneRightCF [MulRightMono M] {x : M} (hx : x≤1) {n : Nat} :
    x^n≤1 := by
  refine propagate (fun k => x^k≤1) ?_ ?_ n
  · exact (pow_zero _).le
  · intro k h
    rw [powSuccLeftCF]
    have h' := mul_le_mul_left hx (x^k)
    rw [one_mul] at h'
    exact le_trans h' h
theorem ltOneRightCF [MulRightMono M] {n : Nat} {x : M} (hn : 0<n) (h : x<1) :
    x^n<1 := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    rw [pow_succ]
    have h' := mul_le_mul_left (leOneRightCF (le_of_lt h) (n:=n)) x
    rw [one_mul] at h'
    exact lt_of_le_of_lt h' h
-- Genuine all-n noncommutative recurrence with exact original left/right
-- monotonicity assumptions, not commutative or positive specialization.
theorem iteratedSquareBound [MulRightMono M] [MulLeftMono M] {a b : M}
    (hab : a^2≤b*a) : ∀ {n : Nat}, n≠0 → a^n≤b^(n-1)*a := by
  intro n hn
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    change a^n.succ≤b^n*a
    refine propagate (fun k => a^k.succ≤b^k*a) ?_ ?_ n
    · rw [pow_one,pow_zero,one_mul]
    · intro k h
      rw [pow_succ a k.succ]
      apply le_trans (mul_le_mul_left h a)
      have A : a*a=a^2 := by rw [pow_succ a 1,pow_one]
      rw [mul_assoc,A]
      have K := mul_le_mul_right hab (b^k)
      rw [←mul_assoc,←pow_succ] at K
      exact K
end Preorder

section Linear
variable {M : Type u} [l : LinearOrder M]
-- Avoid axiom-bearing incidental lattice/linear-order class projections.
local instance cleanLinearPartial : PartialOrder M := l.toPartialOrder
local instance cleanLinearPreorder : Preorder M := l.toPartialOrder.toPreorder
private theorem ltOfNotGeCF {a b : M} (h : ¬b≤a) : a<b := by
  apply lt_of_le_not_ge _ h
  cases l.le_total a b with
  | inl e => exact e
  | inr e => exact False.elim (h e)
private theorem leOfNotGtCF {a b : M} (h : ¬b<a) : a≤b := by
  cases l.toDecidableLE a b with
  | isTrue e => exact e
  | isFalse e => exact False.elim (h (ltOfNotGeCF e))
private theorem eqOrLtCF {a b : M} (h : a≤b) : a=b ∨ a<b := by
  cases l.toDecidableLE b a with
  | isTrue e => exact Or.inl (l.toPartialOrder.le_antisymm _ _ h e)
  | isFalse e => exact Or.inr (lt_of_le_not_ge h e)

variable [Monoid M]

theorem oneLeIffCF [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    1≤x^n ↔ 1≤x :=
  ⟨fun h => leOfNotGtCF fun k => (not_lt_of_ge h) (ltOneLeftCF k hn),
   fun h => oneLeLeft h n⟩
theorem leOneIffCF [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    x^n≤1 ↔ x≤1 :=
  ⟨fun h => leOfNotGtCF fun k => (not_lt_of_ge h) (gtOneLeftCF k hn),
   fun h => leOneLeft h n⟩
theorem gtOneIffCF [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    1<x^n ↔ 1<x :=
  ⟨fun h => ltOfNotGeCF fun k => (not_lt_of_ge (leOneLeft k n)) h,
   fun h => gtOneLeftCF h hn⟩
theorem ltOneIffCF [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    x^n<1 ↔ x<1 :=
  ⟨fun h => ltOfNotGeCF fun k => (not_lt_of_ge (oneLeLeft k n)) h,
   fun h => ltOneLeftCF h hn⟩
theorem exponentLeIffCF [MulLeftStrictMono M] {a : M} {m n : Nat} (ha : 1<a) :
    a^m≤a^n ↔ m≤n := by
  constructor
  · intro h
    exact Nat.le_of_not_gt fun no => (not_lt_of_ge h) (exponentLt ha no)
  · intro h
    cases Nat.eq_or_lt_of_le h with
    | inl e => exact e ▸ le_rfl
    | inr e => exact le_of_lt (exponentLt ha e)
theorem exponentLtIffCF [MulLeftStrictMono M] {a : M} {m n : Nat} (ha : 1<a) :
    a^m<a^n ↔ m<n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro no
    exact not_lt_of_ge ((exponentLeIffCF ha).mpr no) h
  · exact exponentLt ha
theorem baseReflectLtCF [MulLeftMono M] [MulRightMono M] {a b : M} (n : Nat) :
    a^n<b^n → a<b :=
  fun h => ltOfNotGeCF fun no => not_lt_of_ge (baseLe no n) h
theorem baseLeIffCF [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M} {n : Nat}
    (hn : n≠0) : a^n≤b^n ↔ a≤b :=
  ⟨fun h => leOfNotGtCF fun no => not_lt_of_ge h (baseStrict no n hn),
    fun h => (eqOrLtCF h).elim (fun e => e ▸ le_rfl) (fun k => le_of_lt (baseStrict k n hn))⟩
theorem baseLeReflectCF [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M} {n : Nat}
    (hn : n≠0) : a^n≤b^n → a≤b := (baseLeIffCF hn).mp
private theorem leftWeakCF [MulLeftStrictMono M] : MulLeftMono M where
  elim x a b h := (eqOrLtCF h).elim (fun e => e ▸ le_rfl) (fun k => le_of_lt (mul_lt_mul_right k x))
private theorem rightWeakCF [MulRightStrictMono M] : MulRightMono M where
  elim x a b h := (eqOrLtCF h).elim (fun e => e ▸ le_rfl) (fun k => le_of_lt (mul_lt_mul_left k x))
theorem leftStrictIffCF [MulLeftStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    x^n<1 ↔ x<1 := by
  letI : MulLeftMono M := leftWeakCF
  apply ltOneIffCF
  intro h; exact Nat.lt_irrefl 0 (h ▸ hn)
theorem rightStrictIffCF [MulRightStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    x^n<1 ↔ x<1 := by
  letI : MulRightMono M := rightWeakCF
  exact ⟨fun h => ltOfNotGeCF fun k => (not_lt_of_ge (oneLeRightCF k)) h, ltOneRightCF hn⟩
end Linear
section Add
variable {M : Type u} [AddMonoid M] [Preorder M]
theorem nsmulSuccLeftCF (a : M) (n : Nat) : n.succ • a = a+n • a := by
  refine propagate (fun k => k.succ • a=a+k • a) ?_ ?_ n
  · rw [succ_nsmul,zero_nsmul,zero_add,add_zero]
  · intro k h
    calc
      k.succ.succ • a = k.succ • a+a := succ_nsmul a k.succ
      _ = (a+k • a)+a := congrArg (fun x=>x+a) h
      _ = a+(k • a+a) := add_assoc _ _ _
      _ = a+k.succ • a := congrArg (fun x=>a+x) (succ_nsmul a k).symm
theorem addIteratedSquareBound [AddRightMono M] [AddLeftMono M] {a b : M}
    (hab : 2 • a≤b+a) : ∀ {n : Nat}, n≠0 → n • a≤(n-1) • b+a := by
  intro n hn
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    change n.succ • a≤n • b+a
    refine propagate (fun k => k.succ • a≤k • b+a) ?_ ?_ n
    · rw [one_nsmul,zero_nsmul,zero_add]
    · intro k h
      rw [succ_nsmul a k.succ]
      apply le_trans (add_le_add_left h a)
      have A : a+a=2 • a := by rw [succ_nsmul a 1,one_nsmul]
      rw [add_assoc,A]
      have K := add_le_add_right hab (k • b)
      rw [←add_assoc,←succ_nsmul] at K
      exact K
end Add

section AddLinear
variable {M : Type u} [AddMonoid M] [l : LinearOrder M]
local instance cleanLinearPartialAdd : PartialOrder M := l.toPartialOrder
local instance cleanLinearPreorderAdd : Preorder M := l.toPartialOrder.toPreorder
variable [AddLeftMono M]
theorem addNonposIffCF {x : M} {n : Nat} (hn : n≠0) : n • x≤0 ↔ x≤0 := by
  constructor
  · intro h
    apply leOfNotGtCF
    intro hx
    cases n with
    | zero => exact hn rfl
    | succ n =>
      have hN := addExponentMono (le_of_lt hx) (Nat.zero_le n)
      change (0:Nat) • x≤n • x at hN
      rw [zero_nsmul] at hN
      rw [nsmulSuccLeftCF] at h
      have H := add_le_add_right hN x
      rw [add_zero] at H
      exact not_lt_of_ge (le_trans H h) hx
  · intro h
    have H := addExponentAnti h (Nat.zero_le n)
    change n • x≤(0:Nat) • x at H
    rwa [zero_nsmul] at H
theorem addNegIffCF {x : M} {n : Nat} (hn : n≠0) : n • x<0 ↔ x<0 := by
  constructor
  · intro h
    apply ltOfNotGeCF
    intro hx
    have H := addExponentMono hx (Nat.zero_le n)
    change (0:Nat) • x≤n • x at H
    rw [zero_nsmul] at H
    exact not_lt_of_ge H h
  · intro h
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n =>
      have H := addExponentAnti (le_of_lt h) (Nat.zero_le n)
      change n • x≤(0:Nat) • x at H
      rw [zero_nsmul] at H
      rw [nsmulSuccLeftCF]
      have E := add_le_add_right H x
      rw [add_zero] at E
      exact lt_of_le_of_lt E h
end AddLinear

section AddRight
variable {M : Type u} [AddMonoid M] [l : LinearOrder M]
local instance cleanLinearPartialRightAdd : PartialOrder M := l.toPartialOrder
local instance cleanLinearPreorderRightAdd : Preorder M := l.toPartialOrder.toPreorder
private theorem addRightWeakCF [AddRightStrictMono M] : AddRightMono M where
  elim x a b h := (eqOrLtCF h).elim (fun e => e ▸ le_rfl) (fun k => le_of_lt (add_lt_add_left k x))
theorem addRightNegIffCF [AddRightStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    n • x<0 ↔ x<0 := by
  letI : AddRightMono M := addRightWeakCF
  have nonneg : 0≤x → ∀ {k : Nat}, 0≤k • x := by
    intro hx k
    refine propagate (fun i => 0≤i • x) ?_ ?_ k
    · rw [zero_nsmul]
    · intro i h
      rw [nsmulSuccLeftCF]
      have H := add_le_add_left hx (i • x)
      rw [zero_add] at H
      exact le_trans h H
  have nonpos : x≤0 → ∀ {k : Nat}, k • x≤0 := by
    intro hx k
    refine propagate (fun i => i • x≤0) ?_ ?_ k
    · rw [zero_nsmul]
    · intro i h
      rw [nsmulSuccLeftCF]
      have H := add_le_add_left hx (i • x)
      rw [zero_add] at H
      exact le_trans H h
  constructor
  · intro h
    exact ltOfNotGeCF (fun k=>not_lt_of_ge (nonneg k) h)
  · intro h
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 hn)
    | succ k =>
      rw [succ_nsmul]
      have H := add_le_add_left (nonpos (le_of_lt h) (k:=k)) x
      rw [zero_add] at H
      exact lt_of_le_of_lt H h
end AddRight
end Peanlib.CloudPowOrderResidual
