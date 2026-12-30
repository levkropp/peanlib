import CompareTagExact
import Mathlib.Algebra.Order.GroupWithZero.Basic
namespace Peanlib.CloudPowerCut
open Peanlib.CompareTagExact
universe u
set_option linter.unusedSectionVars false
variable {A:Type u}
section
variable [MonoidWithZero A] [l:LinearOrder A] [PosMulStrictMono A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem ltOfNotGe {a b:A} (h:¬b≤a) : a<b := by
  obtain e|e|e:=tri a b
  · exact e
  · exact False.elim (h (le_of_eq e.symm))
  · exact False.elim (h e.le)
private theorem leOfNotGt {a b:A} (h:¬b<a) : a≤b := by
  obtain e|e|e:=tri a b
  · exact e.le
  · exact le_of_eq e
  · exact False.elim (h e)
private theorem eqOrLt {a b:A} (h:a≤b) : a=b∨a<b := by
  obtain e|e|e:=tri a b
  · exact Or.inr e
  · exact Or.inl e
  · exact False.elim ((not_le_of_gt e) h)
private theorem weakL {a b c:A} (ha:0≤a) (h:b≤c) : a*b≤a*c := by
  obtain e|e:=eqOrLt ha
  · rw [←e,zero_mul,zero_mul]
  · obtain q|q:=eqOrLt h
    · rw [q]
    · exact (mul_lt_mul_of_pos_left q e).le
private theorem positivePowSucc {a:A} (h:0<a) (n:Nat) : 0<a^(n+1) := by
  induction n with
  | zero => rw [pow_one];exact h
  | succ n ih =>
    rw [pow_succ]
    have p:=mul_lt_mul_of_pos_left h ih
    rwa [mul_zero] at p
private theorem strictPow [MulPosMono A] {a b:A} (ha:0≤a) (hab:a<b) (n:Nat) : a^(n+1)<b^(n+1) := by
  induction n with
  | zero=>rw [pow_one,pow_one];exact hab
  | succ n ih=>
    rw [pow_succ a (n+1),pow_succ b (n+1)]
    have h1:=mul_le_mul_of_nonneg_right ih.le ha
    have h2:=mul_lt_mul_of_pos_left hab (positivePowSucc (lt_of_le_of_lt ha hab) n)
    exact lt_of_le_of_lt h1 h2
private theorem strictPowNZ [MulPosMono A] {a b:A} (ha:0≤a) (hab:a<b) {n:Nat} (hn:n≠0) : a^n<b^n := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>exact strictPow ha hab n
private theorem weakPow [MulPosMono A] {a b:A} (ha:0≤a) (hab:a≤b) (n:Nat) : a^n≤b^n := by
  cases n with
  | zero=>rw [pow_zero,pow_zero]
  | succ n=>
    obtain e|e:=eqOrLt hab
    · rw [e]
    · exact (strictPow ha e n).le
section Left
variable {a b:A} {n:Nat} [MulPosMono A]
theorem powLeIff (ha:0≤a) (hb:0≤b) (hn:n≠0) : a^n≤b^n↔a≤b := by
  constructor
  · intro h
    exact leOfNotGt (fun e=>not_le_of_gt (strictPowNZ hb e hn) h)
  · intro h;exact weakPow ha h n
theorem powLtIff (ha:0≤a) (hb:0≤b) (hn:n≠0) : a^n<b^n↔a<b := by
  constructor
  · intro h
    exact ltOfNotGe (fun e=>not_lt_of_ge (weakPow hb e n) h)
  · intro h;exact strictPowNZ ha h hn
theorem powInj (ha:0≤a) (hb:0≤b) (hn:n≠0) : a^n=b^n↔a=b := by
  constructor
  · intro h
    exact le_antisymm ((powLeIff ha hb hn).mp (le_of_eq h)) ((powLeIff hb ha hn).mp (le_of_eq h.symm))
  · intro h;rw [h]
end Left
section One
variable {a:A} {m n:Nat} [ZeroLEOneClass A]
private theorem natTri : ∀ m n:Nat,m<n∨m=n∨n<m
  | 0,0=>Or.inr (Or.inl rfl)
  | 0,n+1=>Or.inl (Nat.zero_lt_succ n)
  | m+1,0=>Or.inr (Or.inr (Nat.zero_lt_succ m))
  | m+1,n+1=>by
    obtain e|e|e:=natTri m n
    · exact Or.inl (Nat.succ_lt_succ e)
    · exact Or.inr (Or.inl (congrArg Nat.succ e))
    · exact Or.inr (Or.inr (Nat.succ_lt_succ e))
theorem powRightInj (ha:0<a) (h:a≠1) : Function.Injective (a^· : Nat→A) := by
  intro m n e
  obtain p|p|p:=tri a 1
  · obtain q|q|q:=natTri m n
    · exact False.elim (ne_of_lt (pow_right_strictAnti₀ ha p q) e.symm)
    · exact q
    · exact False.elim (ne_of_lt (pow_right_strictAnti₀ ha p q) e)
  · exact False.elim (h p)
  · obtain q|q|q:=natTri m n
    · exact False.elim (ne_of_lt (pow_right_strictMono₀ p q) e)
    · exact q
    · exact False.elim (ne_of_lt (pow_right_strictMono₀ p q) e.symm)
theorem powRightIff (ha:0<a) (h:a≠1) : a^m=a^n↔m=n := ⟨fun e=>powRightInj ha h e,fun e=>congrArg (fun z=>a^z) e⟩
private theorem commutePow (a:A) (n:Nat) : a*a^n=a^n*a := by
  induction n with
  | zero=>rw [pow_zero,mul_one,one_mul]
  | succ n ih=>rw [pow_succ,←mul_assoc,ih,mul_assoc]
private theorem powSuccLeft (a:A) (n:Nat) : a^(n+1)=a*a^n := (pow_succ a n).trans (commutePow a n).symm
private theorem powWeakOne (h0:0≤a) (h1:a≤1) (n:Nat) : a^n≤1 := by
  induction n with
  | zero=>rw [pow_zero]
  | succ n ih=>
    rw [powSuccLeft]
    have q:=weakL h0 ih
    rw [mul_one] at q
    exact le_trans q h1
private theorem oneWeakPow (h:1≤a) (n:Nat) : 1≤a^n := by
  induction n with
  | zero=>rw [pow_zero]
  | succ n ih=>
    rw [powSuccLeft]
    have q:=weakL (le_trans zero_le_one h) ih
    rw [mul_one] at q
    exact le_trans h q
private theorem powStrictOne (h0:0≤a) (h1:a<1) (hn:n≠0) : a^n<1 := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    rw [powSuccLeft]
    have q:=weakL h0 (powWeakOne h0 h1.le n)
    rw [mul_one] at q
    exact lt_of_le_of_lt q h1
private theorem oneStrictPow (h:1<a) (hn:n≠0) : 1<a^n := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    rw [powSuccLeft]
    have q:=weakL (le_trans zero_le_one h.le) (oneWeakPow h.le n)
    rw [mul_one] at q
    exact lt_of_lt_of_le h q
theorem powLeOneIff (ha:0≤a) (hn:n≠0) : a^n≤1↔a≤1 := ⟨fun h=>leOfNotGt (fun e=>not_le_of_gt (oneStrictPow e hn) h),fun h=>powWeakOne ha h n⟩
theorem oneLePowIff (ha:0≤a) (hn:n≠0) : 1≤a^n↔1≤a := ⟨fun h=>leOfNotGt (fun e=>not_le_of_gt (powStrictOne ha e hn) h),fun h=>oneWeakPow h n⟩
theorem powLtOneIff (ha:0≤a) (hn:n≠0) : a^n<1↔a<1 := ⟨fun h=>ltOfNotGe (fun e=>not_lt_of_ge (oneWeakPow e n) h),fun h=>powStrictOne ha h hn⟩
theorem oneLtPowIff (ha:0≤a) (hn:n≠0) : 1<a^n↔1<a := ⟨fun h=>ltOfNotGe (fun e=>not_lt_of_ge (powWeakOne ha e n) h),fun h=>oneStrictPow h hn⟩
theorem powEqOneIff (ha:0≤a) (hn:n≠0) : a^n=1↔a=1 := by
  constructor
  · intro h
    exact le_antisymm ((powLeOneIff ha hn).mp (le_of_eq h)) ((oneLePowIff ha hn).mp (le_of_eq h.symm))
  · intro h
    exact le_antisymm (powWeakOne ha (le_of_eq h) n) (oneWeakPow (le_of_eq h.symm) n)
theorem sqLeOneIff (ha:0≤a) : a^2≤1↔a≤1 := powLeOneIff ha (fun h=>Nat.noConfusion h)
theorem sqLtOneIff (ha:0≤a) : a^2<1↔a<1 := powLtOneIff ha (fun h=>Nat.noConfusion h)
theorem oneLeSqIff (ha:0≤a) : 1≤a^2↔1≤a := oneLePowIff ha (fun h=>Nat.noConfusion h)
theorem oneLtSqIff (ha:0≤a) : 1<a^2↔1<a := oneLtPowIff ha (fun h=>Nat.noConfusion h)
end One
section Reflect
variable {a b:A} {n:Nat} [MulPosMono A]
theorem ltPowReflect (n:Nat) (hb:0≤b) (h:a^n<b^n) : a<b := ltOfNotGe (fun e=>not_lt_of_ge (weakPow hb e n) h)
theorem lePowReflect (hn:n≠0) (hb:0≤b) (h:a^n≤b^n) : a≤b := leOfNotGt (fun e=>not_le_of_gt (strictPowNZ hb e hn) h)
theorem sqEqSq (ha:0≤a) (hb:0≤b) : a^2=b^2↔a=b := powInj ha hb (fun h=>Nat.noConfusion h)
theorem ltMulSelfReflect (hb:0≤b) : a*a<b*b→a<b := by
  intro h
  apply ltPowReflect 2 hb
  rwa [pow_two,pow_two]
theorem sqLtSq (ha:0≤a) (hb:0≤b) : a^2<b^2↔a<b := powLtIff ha hb (fun h=>Nat.noConfusion h)
theorem sqLeSq (ha:0≤a) (hb:0≤b) : a^2≤b^2↔a≤b := powLeIff ha hb (fun h=>Nat.noConfusion h)
end Reflect
end
end Peanlib.CloudPowerCut
