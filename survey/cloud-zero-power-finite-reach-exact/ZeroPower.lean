import PowOrderPort
import Mathlib.Algebra.Order.GroupWithZero.Basic
namespace Peanlib.CloudZeroPower
open Peanlib.CloudPowOrder Peanlib.CloudFinSuccOrder Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
variable {M : Type u} [MonoidWithZero M]
section Preorder
variable [Preorder M] {a b : M} {m n : Nat}
theorem succNonneg [PosMulMono M] (ha : 0≤a) : ∀ n:Nat,0≤a^(n+1) := by
  intro n
  refine propagate (fun k => 0≤a^(k+1)) ?_ ?_ n
  · rw [pow_one]; exact ha
  · intro k h
    rw [pow_succ]
    have q := mul_le_mul_of_nonneg_left ha h
    rwa [mul_zero] at q
theorem nonneg [ZeroLEOneClass M] [PosMulMono M] (ha : 0≤a) : ∀ n:Nat,0≤a^n := by
  intro n
  refine propagate (fun k => 0≤a^k) ?_ ?_ n
  · rw [pow_zero]; exact zero_le_one
  · intro k h
    rw [pow_succ]
    have q:=mul_le_mul_of_nonneg_left ha h
    rwa [mul_zero] at q
theorem zeroLeOne [ZeroLEOneClass M] : ∀ n:Nat,(0:M)^n≤1 := by
  intro n
  refine propagate (fun k => (0:M)^k≤1) ?_ ?_ n
  · rw [pow_zero]
  · intro k h
    rw [pow_succ,mul_zero]; exact zero_le_one
theorem exponentAnti [PosMulMono M] (ha0:0≤a) (ha1:a≤1) : Antitone (fun n:Nat=>a^n) := by
  haveI : ZeroLEOneClass M := ⟨le_trans ha0 ha1⟩
  apply weakReachRev
  intro k
  rw [pow_succ]
  have q:=mul_le_mul_of_nonneg_left ha1 (nonneg ha0 k)
  rwa [mul_one] at q
theorem antiLe [PosMulMono M] (ha0:0≤a) (ha1:a≤1) {m n:Nat} (h:m≤n) : a^n≤a^m := exponentAnti ha0 ha1 h
theorem leSelf [PosMulMono M] (ha0:0≤a) (ha1:a≤1) (hn:n≠0) : a^n≤a := by
  have q:=exponentAnti ha0 ha1 (Nat.pos_of_ne_zero hn)
  change a^n≤a^1 at q
  rwa [pow_one] at q
theorem squareLe [PosMulMono M] (ha0:0≤a) (ha1:a≤1) : a^2≤a := leSelf ha0 ha1 (by decide)
theorem leOne [PosMulMono M] {n:Nat} (ha0:0≤a) (ha1:a≤1) : a^n≤1 := by
  have q:=exponentAnti ha0 ha1 (Nat.zero_le n)
  change a^n≤a^0 at q
  rwa [pow_zero] at q
private theorem commutePow (a:M) (n:Nat) : a*a^n=a^n*a := by
  induction n with
  | zero=>rw [pow_zero,mul_one,one_mul]
  | succ n ih=>rw [pow_succ,←mul_assoc,ih,mul_assoc]
private theorem powSuccLeft (a:M) (n:Nat) : a^(n+1)=a*a^n := (pow_succ a n).trans (commutePow a n).symm
theorem ltOne [PosMulMono M] (ha0:0≤a) (ha1:a<1) : ∀ {n:Nat},n≠0→a^n<1 := by
  intro n hn
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n =>
    rw [powSuccLeft]
    have q := mul_le_mul_of_nonneg_left (leOne (n:=n) ha0 ha1.le) ha0
    rw [mul_one] at q; exact lt_of_le_of_lt q ha1
theorem exponentMono [ZeroLEOneClass M] [PosMulMono M] (ha:1≤a) : Monotone (a^· : Nat→M) := by
  apply weakReach
  intro k
  rw [pow_succ]
  have q:=mul_le_mul_of_nonneg_left ha (nonneg (le_trans zero_le_one ha) k)
  rwa [mul_one] at q
theorem oneLe [ZeroLEOneClass M] [PosMulMono M] (ha:1≤a) {n:Nat} : 1≤a^n := by
  have q:=exponentMono ha (Nat.zero_le n)
  change a^0≤a^n at q
  rwa [pow_zero] at q
theorem oneLt [ZeroLEOneClass M] [PosMulMono M] (ha:1<a) : ∀ {n:Nat},n≠0→1<a^n := by
  intro n hn
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    rw [powSuccLeft]
    have q:=mul_le_mul_of_nonneg_left (oneLe (n:=n) ha.le) (le_trans zero_le_one ha.le)
    rw [mul_one] at q
    exact lt_of_lt_of_le ha q
theorem branchLe [ZeroLEOneClass M] [PosMulMono M] (h:1≤a∧n≤m∨0≤a∧a≤1∧m≤n) : a^n≤a^m := by
  obtain ⟨ha,hm⟩|⟨h0,ha,hm⟩:=h
  · exact exponentMono ha hm
  · exact exponentAnti h0 ha hm
theorem exponentLe [ZeroLEOneClass M] [PosMulMono M] (ha:1≤a) (h:m≤n) : a^m≤a^n := exponentMono ha h
theorem selfLe [ZeroLEOneClass M] [PosMulMono M] (ha:1≤a) (hn:n≠0) : a≤a^n := by
  have q:=exponentMono ha (Nat.pos_of_ne_zero hn)
  change a^1≤a^n at q
  rwa [pow_one] at q
theorem selfLePos [ZeroLEOneClass M] [PosMulMono M] (ha:1≤a) (hn:0<n) : a≤a^n := selfLe ha (Nat.ne_of_gt hn)
theorem baseLe [PosMulMono M] [MulPosMono M] (ha:0≤a) (hab:a≤b) : ∀ n:Nat,a^n≤b^n := by
  intro n
  cases n with
  | zero=>rw [pow_zero,pow_zero]
  | succ n=>
    refine propagate (fun k=>a^(k+1)≤b^(k+1)) ?_ ?_ n
    · rw [pow_one,pow_one]; exact hab
    · intro k h
      change a^((k+1)+1)≤b^((k+1)+1)
      rw [pow_succ a (k+1),pow_succ b (k+1)]
      exact le_trans (mul_le_mul_of_nonneg_right h ha) (mul_le_mul_of_nonneg_left hab (succNonneg (le_trans ha hab) k))
theorem baseMono [PosMulMono M] [MulPosMono M] : MonotoneOn (fun a:M=>a^n) {x|0≤x} := fun _ ha _ _ hab=>baseLe ha hab n
end Preorder
section Partial
variable [PartialOrder M] {a b:M} {m n:Nat} [PosMulStrictMono M]
theorem succPos (ha:0<a) : ∀ n:Nat,0<a^(n+1) := by
  intro n
  refine propagate (fun k=>0<a^(k+1)) ?_ ?_ n
  · rw [pow_one]; exact ha
  · intro k h
    rw [pow_succ]
    have q:=mul_lt_mul_of_pos_left ha h
    rwa [mul_zero] at q
theorem pos [ZeroLEOneClass M] (ha:0<a) : ∀ n:Nat,0<a^n := by
  intro n
  cases n with
  | zero =>
    rw [pow_zero]
    exact lt_of_le_of_ne zero_le_one (fun e=>by
      have h: a=0 := by calc
        a=1*a := (one_mul a).symm
        _=0*a := congrArg (fun x:M=>x*a) e.symm
        _=0 := zero_mul a
      exact (ne_of_gt ha) h)
  | succ n=> exact succPos ha n
theorem baseLt [MulPosMono M] (hab:a<b) (ha:0≤a) : ∀ {n:Nat},n≠0→a^n<b^n := by
  intro n hn
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    refine propagate (fun k=>a^(k+1)<b^(k+1)) ?_ ?_ n
    · rw [pow_one,pow_one]; exact hab
    · intro k h
      change a^((k+1)+1)<b^((k+1)+1)
      rw [pow_succ a (k+1),pow_succ b (k+1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.le ha) (mul_lt_mul_of_pos_left hab (succPos (lt_of_le_of_lt ha hab) k))
theorem baseStrict [MulPosMono M] (hn:n≠0) : StrictMonoOn (·^n : M→M) {a|0≤a} := fun _ ha _ _ hab=>baseLt hab ha hn
section One
variable [ZeroLEOneClass M]
theorem exponentStrict (ha:1<a) : StrictMono (a^· : Nat→M) := by
  intro i j hij
  apply finiteReach (·<·) (fun _ _ _=>lt_trans) (fun k=>a^k) _ i j hij
  intro k
  rw [pow_succ]
  have q:=mul_lt_mul_of_pos_left ha (pos (lt_of_le_of_lt zero_le_one ha) k)
  rwa [mul_one] at q
theorem exponentLt (ha:1<a) (h:m<n) : a^m<a^n := exponentStrict ha h
theorem exponentLtIff (ha:1<a) : a^n<a^m↔n<m := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy n m with e|e|e
    · exact e
    · cases e; exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (exponentStrict ha e))
  · exact fun h=>exponentStrict ha h
theorem exponentLeIff (ha:1<a) : a^n≤a^m↔n≤m := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun e=>not_le_of_gt (exponentStrict ha e) h)
  · intro h
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [e]
    · exact (exponentStrict ha e).le
theorem selfLt (ha:1<a) (h:1<m) : a<a^m := by
  have q:=exponentStrict ha h
  change a^1<a^m at q
  rwa [pow_one] at q
end One
theorem exponentAntiStrict (h0:0<a) (h1:a<1) : StrictAnti (a^· : Nat→M) := by
  haveI : ZeroLEOneClass M := ⟨le_of_lt (lt_trans h0 h1)⟩
  intro i j hij
  apply finiteReach (fun x y=>y<x) (fun _ _ _ h k=>lt_trans k h) (fun k=>a^k) _ i j hij
  intro k
  rw [pow_succ]
  have q:=mul_lt_mul_of_pos_left h1 (pos h0 k)
  rwa [mul_one] at q
theorem antiLeIff (h0:0<a) (h1:a<1) : a^m≤a^n↔n≤m := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun e=>not_le_of_gt (exponentAntiStrict h0 h1 e) h)
  · intro h
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [e]
    · exact (exponentAntiStrict h0 h1 e).le
theorem antiLtIff (h0:0<a) (h1:a<1) : a^m<a^n↔n<m := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy n m with e|e|e
    · exact e
    · cases e; exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (exponentAntiStrict h0 h1 e))
  · exact fun h=>exponentAntiStrict h0 h1 h
theorem antiLt (h0:0<a) (h1:a<1) (h:m<n) : a^n<a^m := exponentAntiStrict h0 h1 h
theorem ltSelf (h0:0<a) (h1:a<1) (h:1<n) : a^n<a := by
  have q:=exponentAntiStrict h0 h1 h
  change a^n<a^1 at q
  rwa [pow_one] at q
end Partial
end Peanlib.CloudZeroPower
