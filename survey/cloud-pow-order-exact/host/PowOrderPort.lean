-- Stock-checked source candidates; only the 19 listed in the exact ledger receive coverage.
import CastMapPrimePort
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
namespace Peanlib.CloudPowOrder
open Peanlib.CloudNatCastMapPrime Peanlib.CloudFinSuccOrder
universe u v
set_option linter.unusedSectionVars false

-- The same checked PA finite predecessor/strict-index path used by prior
-- exact finite order ports, for arbitrary supplied preorder and relation.
theorem finiteReach {α : Type u} (r : α → α → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (f : Nat → α) (hs : ∀ n, r (f n) (f n.succ))
    (i j : Nat) (h : i < j) : r (f i) (f j) := by
  let F : Fin j.succ → α := fun n => f n.val
  let a : Fin j.succ := ⟨i,Nat.lt_trans h (Nat.lt_succ_self j)⟩
  let b : Fin j.succ := ⟨j,Nat.lt_succ_self j⟩
  have step : ∀ k : Fin j, r (F k.castSucc) (F k.succ) := fun k => hs k.val
  exact (liftRelation r trans F).mpr step a b h

theorem weakReach {α : Type u} [Preorder α] (f : Nat → α)
    (hs : ∀ n, f n ≤ f n.succ) : Monotone f := by
  intro i j h
  cases Nat.eq_or_lt_of_le h with
  | inl equal => exact equal ▸ le_rfl
  | inr lt => exact finiteReach (· ≤ ·) (fun _ _ _ => le_trans) f hs i j lt

theorem weakReachRev {α : Type u} [Preorder α] (f : Nat → α)
    (hs : ∀ n, f n.succ ≤ f n) : Antitone f := by
  intro i j h
  cases Nat.eq_or_lt_of_le h with
  | inl equal => exact equal ▸ le_rfl
  | inr lt => exact finiteReach (fun a b => b≤a) (fun _ _ _ h k => le_trans k h) f hs i j lt

section Preorder
variable {M : Type u} [Monoid M] [Preorder M]
theorem exponentMono [MulLeftMono M] {a : M} (ha : 1≤a) :
    Monotone fun n : Nat => a^n := by
  apply weakReach
  intro n
  rw [pow_succ]
  have h := mul_le_mul_right ha (a^n)
  rwa [mul_one] at h

theorem exponentAnti [MulLeftMono M] {a : M} (ha : a≤1) :
    Antitone fun n : Nat => a^n := by
  apply weakReachRev
  intro n
  rw [pow_succ]
  have h := mul_le_mul_right ha (a^n)
  rwa [mul_one] at h

theorem oneLeLeft [MulLeftMono M] {a : M} (ha : 1≤a) :
    ∀ n : Nat, 1≤a^n := by
  intro n
  have h := exponentMono ha (Nat.zero_le n)
  change a^0 ≤ a^n at h
  rwa [pow_zero] at h

theorem leOneLeft [MulLeftMono M] {a : M} (ha : a≤1) (n : Nat) :
    a^n≤1 := by
  have h := exponentAnti ha (Nat.zero_le n)
  change a^n ≤ a^0 at h
  rwa [pow_zero] at h

theorem ltOneLeft [MulLeftMono M] {a : M} {n : Nat} (ha : a<1) (hn : n≠0) :
    a^n<1 := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [pow_succ']
    have h := mul_le_mul_right (leOneLeft (le_of_lt ha) n) a
    rw [mul_one] at h
    exact lt_of_le_of_lt h ha

theorem gtOneLeft [MulLeftMono M] {a : M} (ha : 1<a) {k : Nat} (hk : k≠0) :
    1<a^k := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    rw [pow_succ']
    have h := mul_le_mul_right (oneLeLeft (le_of_lt ha) k) a
    rw [mul_one] at h
    exact lt_of_lt_of_le ha h

theorem exponentLe [MulLeftMono M] {a : M} {n m : Nat}
    (ha : 1≤a) (h : n≤m) : a^n≤a^m := exponentMono ha h

theorem exponentLeReverse [MulLeftMono M] {a : M} {n m : Nat}
    (ha : a≤1) (h : n≤m) : a^m≤a^n := exponentAnti ha h

theorem leSelfPow [MulLeftMono M] {a : M} {n : Nat} (ha : 1≤a) (hn : n≠0) :
    a≤a^n := by
  have h : 1≤n := by cases n with
    | zero => exact False.elim (hn rfl)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have h' := exponentMono ha h
  change a^1≤a^n at h'
  rw [pow_one] at h'; exact h'

theorem exponentStrict [MulLeftStrictMono M] {a : M} (ha : 1<a) :
    StrictMono ((a^·) : Nat→M) := by
  intro n m h
  apply finiteReach (·<·) (fun _ _ _ => lt_trans) (fun k => a^k) _ n m h
  intro k
  rw [pow_succ]
  have h' := mul_lt_mul_right ha (a^k)
  rwa [mul_one] at h'

theorem exponentLt [MulLeftStrictMono M] {a : M} {n m : Nat}
    (ha : 1<a) (h : n<m) : a^n<a^m := exponentStrict ha h

theorem oneLeRight [MulRightMono M] {x : M} (hx : 1≤x) :
    ∀ {n : Nat}, 1≤x^n := by
  intro n
  refine propagate (fun k => 1≤x^k) ?_ ?_ n
  · exact (pow_zero _).ge
  · intro k h
    rw [pow_succ']
    have h' := mul_le_mul_left hx (x^k)
    rw [one_mul] at h'
    exact le_trans h h'

theorem leOneRight [MulRightMono M] {x : M} (hx : x≤1) {n : Nat} :
    x^n≤1 := by
  refine propagate (fun k => x^k≤1) ?_ ?_ n
  · exact (pow_zero _).le
  · intro k h
    rw [pow_succ']
    have h' := mul_le_mul_left hx (x^k)
    rw [one_mul] at h'
    exact le_trans h' h

theorem ltOneRight [MulRightMono M] {n : Nat} {x : M}
    (hn : 0<n) (h : x<1) : x^n<1 := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    rw [pow_succ]
    have h' := mul_le_mul_left (leOneRight (le_of_lt h) (n:=n)) x
    rw [one_mul] at h'
    exact lt_of_le_of_lt h' h

theorem baseLe [MulLeftMono M] [MulRightMono M] {a b : M}
    (hab : a≤b) : ∀ n : Nat, a^n≤b^n := by
  intro n
  refine propagate (fun k => a^k≤b^k) ?_ ?_ n
  · simpa only [pow_zero] using (le_rfl : (1:M)≤1)
  · intro k h
    rw [pow_succ,pow_succ]
    exact le_trans (mul_le_mul_right hab (a^k)) (mul_le_mul_left h b)

theorem baseStrict [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M}
    (hab : a<b) (n : Nat) (hn : n≠0) : a^n<b^n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    refine propagate (fun k => a^k.succ<b^k.succ) ?_ ?_ n
    · rw [pow_one,pow_one]; exact hab
    · intro k h
      change a^k.succ.succ < b^k.succ.succ
      rw [pow_succ a k.succ,pow_succ b k.succ]
      exact lt_trans (mul_lt_mul_right hab (a^k.succ)) (mul_lt_mul_left h b)

theorem strictPowConst {β : Type v} [Preorder β] [MulLeftStrictMono M] [MulRightStrictMono M]
    {f : β→M} (hf : StrictMono f) : ∀ {n : Nat}, n≠0 → StrictMono (f · ^ n) :=
  fun {n} hn a b h => baseStrict (hf h) n hn

theorem strictBaseMono [MulLeftStrictMono M] [MulRightStrictMono M] {n : Nat} (hn : n≠0) :
    StrictMono (· ^ n : M→M) := fun _ _ h => baseStrict h n hn

theorem strictBaseLt [MulLeftStrictMono M] [MulRightStrictMono M] {n : Nat}
    (hn : n≠0) {a b : M} (hab : a<b) : a^n<b^n := baseStrict hab n hn

theorem monoPowConst {β : Type v} [Preorder β] [MulLeftMono M] [MulRightMono M]
    {f : β→M} (hf : Monotone f) : ∀ n : Nat, Monotone fun a => f a^n :=
  fun n _ _ h => baseLe (hf h) n

theorem baseMono [MulLeftMono M] [MulRightMono M] (n : Nat) :
    Monotone fun a : M => a^n := fun _ _ h => baseLe h n

theorem combinedLe [MulLeftMono M] [MulRightMono M] {a b : M} (hab : a≤b)
    (ht : 1≤b) {m n : Nat} (hmn : m≤n) : a^m≤b^n :=
  le_trans (baseLe hab m) (exponentMono ht hmn)
end Preorder

theorem supPow {M : Type u} [Monoid M] [SemilatticeSup M] [MulLeftMono M] [MulRightMono M]
    {a b : M} {n : Nat} : a^n ⊔ b^n ≤ (a⊔b)^n :=
  sup_le (baseLe le_sup_left n) (baseLe le_sup_right n)
theorem infPow {M : Type u} [Monoid M] [SemilatticeInf M] [MulLeftMono M] [MulRightMono M]
    {a b : M} {n : Nat} : (a⊓b)^n ≤ a^n ⊓ b^n :=
  le_inf (baseLe inf_le_left n) (baseLe inf_le_right n)

section Linear
variable {M : Type u} [Monoid M] [LinearOrder M]
theorem oneLeIff [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    1≤x^n ↔ 1≤x :=
  ⟨fun h => le_of_not_gt fun k => (not_lt_of_ge h) (ltOneLeft k hn),
   fun h => oneLeLeft h n⟩
theorem leOneIff [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    x^n≤1 ↔ x≤1 :=
  ⟨fun h => le_of_not_gt fun k => (not_lt_of_ge h) (gtOneLeft k hn),
   fun h => leOneLeft h n⟩
theorem gtOneIff [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    1<x^n ↔ 1<x :=
  ⟨fun h => lt_of_not_ge fun k => (not_lt_of_ge (leOneLeft k n)) h,
   fun h => gtOneLeft h hn⟩
theorem ltOneIff [MulLeftMono M] {x : M} {n : Nat} (hn : n≠0) :
    x^n<1 ↔ x<1 :=
  ⟨fun h => lt_of_not_ge fun k => (not_lt_of_ge (oneLeLeft k n)) h,
   fun h => ltOneLeft h hn⟩
theorem exponentLeIff [MulLeftStrictMono M] {a : M} {m n : Nat} (ha : 1<a) :
    a^m≤a^n ↔ m≤n :=
  (exponentStrict ha).le_iff_le
theorem exponentLtIff [MulLeftStrictMono M] {a : M} {m n : Nat} (ha : 1<a) :
    a^m<a^n ↔ m<n :=
  (exponentStrict ha).lt_iff_lt
theorem baseReflectLt [MulLeftMono M] [MulRightMono M] {a b : M} (n : Nat) :
    a^n<b^n → a<b := (baseMono n).reflect_lt
theorem baseLeIff [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M} {n : Nat}
    (hn : n≠0) : a^n≤b^n ↔ a≤b := (strictBaseMono hn).le_iff_le
theorem baseLeReflect [MulLeftStrictMono M] [MulRightStrictMono M] {a b : M} {n : Nat}
    (hn : n≠0) : a^n≤b^n → a≤b := (baseLeIff hn).mp
-- Strict-to-weak class projections must be tested for zero saved axioms;
-- these three original full types stay candidates until checked.
theorem leftStrictIff [MulLeftStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    x^n<1 ↔ x<1 := by
  letI := mulLeftMono_of_mulLeftStrictMono M
  apply ltOneIff
  intro h; exact Nat.lt_irrefl 0 (h ▸ hn)
theorem rightStrictIff [MulRightStrictMono M] {n : Nat} {x : M} (hn : 0<n) :
    x^n<1 ↔ x<1 := by
  letI := mulRightMono_of_mulRightStrictMono M
  exact ⟨fun h => lt_of_not_ge fun k => (not_lt_of_ge (oneLeRight k)) h,
    ltOneRight hn⟩
end Linear
section Add
variable {M : Type u} [AddMonoid M] [Preorder M]
theorem addExponentMono [AddLeftMono M] {a : M} (ha : 0≤a) :
    Monotone fun n : Nat => n • a := by
  apply weakReach
  intro n
  rw [succ_nsmul]
  have h := add_le_add_right ha (n • a)
  rwa [add_zero] at h
theorem addExponentAnti [AddLeftMono M] {a : M} (ha : a≤0) :
    Antitone fun n : Nat => n • a := by
  apply weakReachRev
  intro n
  rw [succ_nsmul]
  have h := add_le_add_right ha (n • a)
  rwa [add_zero] at h
theorem addSelfLe [AddLeftMono M] {a : M} {n : Nat} (ha : 0≤a) (hn : n≠0) :
    a≤n • a := by
  have h : 1≤n := by cases n with
    | zero => exact False.elim (hn rfl)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have h' := addExponentMono ha h
  change (1:Nat) • a≤n • a at h'
  rwa [one_nsmul] at h'
theorem addBaseLe [AddLeftMono M] [AddRightMono M] {a b : M}
    (hab : a≤b) : ∀ n : Nat, n • a≤n • b := by
  intro n
  refine propagate (fun k => k • a≤k • b) ?_ ?_ n
  · simpa only [zero_nsmul] using (le_rfl : (0:M)≤0)
  · intro k h
    rw [succ_nsmul,succ_nsmul]
    exact le_trans (add_le_add_right hab (k • a)) (add_le_add_left h b)
theorem addCombinedLe [AddLeftMono M] [AddRightMono M] {a b : M} (hab : a≤b)
    (ht : 0≤b) {m n : Nat} (hmn : m≤n) : m • a≤n • b :=
  le_trans (addBaseLe hab m) (addExponentMono ht hmn)
end Add

section AddLinear
variable {M : Type u} [AddMonoid M] [LinearOrder M] [AddLeftMono M]
theorem addNonposIff {x : M} {n : Nat} (hn : n≠0) : n • x≤0 ↔ x≤0 := by
  constructor
  · intro h
    by_contra no
    have hx := lt_of_not_ge no
    cases n with
    | zero => exact hn rfl
    | succ n =>
      have hN := addExponentMono (le_of_lt hx) (Nat.zero_le n)
      change (0:Nat) • x≤n • x at hN
      rw [zero_nsmul] at hN
      rw [succ_nsmul'] at h
      have H := add_le_add_right hN x
      rw [add_zero] at H
      exact not_lt_of_ge (le_trans H h) hx
  · intro h
    have H := addExponentAnti h (Nat.zero_le n)
    change n • x≤(0:Nat) • x at H
    rwa [zero_nsmul] at H
theorem addNegIff {x : M} {n : Nat} (hn : n≠0) : n • x<0 ↔ x<0 := by
  constructor
  · intro h
    apply lt_of_not_ge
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
      rw [succ_nsmul']
      have E := add_le_add_right H x
      rw [add_zero] at E
      exact lt_of_le_of_lt E h
end AddLinear
end Peanlib.CloudPowOrder
