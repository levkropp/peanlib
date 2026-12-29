-- Source-only proof draft, prior authentic checked PA gap root.
import MonotoneGap
import Mathlib.Order.RelSeries
namespace Peanlib.CloudRelSeriesTransitive
open scoped SetRel
open Peanlib.MonotoneGap
universe u
set_option maxHeartbeats 0

private theorem walkGap {α : Type u} {r : SetRel α α} [r.IsTrans]
    (x : RelSeries r) (i : Fin (x.length+1)) (k : Nat)
    (hk : i.val+k.succ < x.length+1) :
    x i ~[r] x ⟨i.val+k.succ,hk⟩ := by
  induction k with
  | zero =>
    let s : Fin x.length := ⟨i.val, Nat.lt_of_succ_lt_succ hk⟩
    exact x.step s
  | succ k ih =>
    let s : Fin x.length := ⟨i.val+k.succ, Nat.lt_of_succ_lt_succ hk⟩
    exact r.trans (ih (Nat.lt_trans (Nat.lt_succ_self _) hk)) (x.step s)

theorem relLT {α : Type u} {r : SetRel α α} [r.IsTrans]
    (x : RelSeries r) {i j : Fin (x.length+1)} (h : i < j) :
    x i ~[r] x j := by
  obtain ⟨k,e⟩ := natGapLT (show i.val < j.val from h)
  have hk : i.val+k.succ < x.length+1 := e.symm ▸ j.isLt
  have e' : (⟨i.val+k.succ,hk⟩ : Fin (x.length+1)) = j := Fin.ext e
  exact e' ▸ walkGap x i k hk

theorem relLEorEq {α : Type u} {r : SetRel α α} [r.IsTrans]
    (x : RelSeries r) {i j : Fin (x.length+1)} (h : i ≤ j) :
    x i ~[r] x j ∨ x i = x j := by
  cases Nat.lt_or_eq_of_le (show i.val ≤ j.val from h) with
  | inl h => exact Or.inl (relLT x h)
  | inr e => exact Or.inr (congrArg x.toFun (Fin.ext e))

section LTSeries
variable {α : Type u} [Preorder α]

theorem strict {α : Type u} [Preorder α] (x : LTSeries α) :
    ∀ ⦃i j : Fin (x.length+1)⦄, i.val < j.val → x.toFun i < x.toFun j := by
  letI : SetRel.IsTrans ({(a,b) : α × α | a<b} : SetRel α α) :=
    ⟨fun _ _ _ h k => lt_trans h k⟩
  exact fun _ _ h => relLT x h

theorem mono (x : LTSeries α) :
    ∀ ⦃i j : Fin (x.length+1)⦄, i.val ≤ j.val → x.toFun i ≤ x.toFun j := by
  intro i j h
  cases Nat.lt_or_eq_of_le (show i.val ≤ j.val from h) with
  | inl h => exact le_of_lt (strict x h)
  | inr e => exact le_of_eq (congrArg x.toFun (Fin.ext e))

private def zeroCF (n:Nat) : Fin (n+1) :=
  ⟨0 % (n+1), Nat.mod_lt 0 (Nat.succ_pos n)⟩

theorem headLE (x : LTSeries α) (n : Fin (x.length+1)) :
    x.toFun (zeroCF x.length) ≤ x.toFun n := by
  apply mono x
  change 0 % (x.length+1) ≤ n.val
  rw [Nat.zero_mod]
  exact Nat.zero_le _

theorem headLast (x : LTSeries α) :
    x.toFun (zeroCF x.length) ≤ x.toFun ⟨x.length,Nat.lt_succ_self _⟩ :=
  headLE x ⟨x.length,Nat.lt_succ_self _⟩
end LTSeries
end Peanlib.CloudRelSeriesTransitive
