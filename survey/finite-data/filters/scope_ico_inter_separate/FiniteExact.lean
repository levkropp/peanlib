import Mathlib.Data.List.Intervals
import Arithmetic
namespace Peanlib.ScopeIco
set_option genInjectivity false

theorem subZero {x y : Nat} (h : x ≤ y) : x-y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem subGraph (a b : Nat) : ((a ≤ b → a + (b-a) = b) ∧ (b ≤ a → b-a = 0)) := by
  refine ⟨?_, subZero⟩
  intro h
  obtain ⟨z, e⟩ := Nat.le.dest h
  have hz : z = b-a := (undo a z).symm.trans (congrArg (fun n => n-a) e)
  exact (congrArg (fun n => a+n) hz).symm.trans e

theorem rangeIndex (a d i : Nat) (h : i < (List.range' a d).length) : (List.range' a d)[i] = a+i := by
  induction d generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    change i < (a :: List.range' (a+1) d).length at h
    change (a :: List.range' (a+1) d)[i] = a+i
    cases i with
    | zero => rfl
    | succ i =>
      have h' : i < (List.range' (a+1) d).length := Nat.lt_of_succ_lt_succ h
      exact (ih (a+1) i h').trans ((Nat.succ_add a i).trans (Nat.add_succ a i).symm)

theorem icoIndex (a b i : Nat) (h : i < (List.Ico a b).length) : (List.Ico a b)[i] = a+i := rangeIndex a (b-a) i h

theorem icoLength (a b : Nat) : (List.Ico a b).length = b-a := List.length_range'

theorem icoMemIndex (a b x : Nat) : x ∈ List.Ico a b ↔ ∃ i : Nat, i < b-a ∧ x = a+i := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, (icoLength a b) ▸ hi, he.symm.trans (icoIndex a b i hi)⟩
  · intro h
    obtain ⟨i, hi, he⟩ := h
    have hi' : i < (List.Ico a b).length := (icoLength a b).symm ▸ hi
    exact List.mem_iff_getElem.mpr ⟨i, hi', (icoIndex a b i hi').trans he.symm⟩

theorem pairwiseFromIndex {α : Type u} {R : α → α → Prop} (l : List α)
    (h : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → R l[i] l[j]) : l.Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    apply List.Pairwise.cons
    · intro x hx
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
      have g : R a l[i] := h 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi) (Nat.zero_lt_succ _)
      exact he ▸ g
    · apply ih
      intro i j hi hj hij
      exact h (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
end Peanlib.ScopeIco
namespace Peanlib.ScopeIco

theorem filterTrue {α : Type u} (p : α → Bool) (l : List α)
    (h : ∀ x, x ∈ l → p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : p x = true := h x (.head _)
    have t : l.filter p = l := ih (fun y hy => h y (.tail x hy))
    rw [List.filter.eq_2, e]
    exact congrArg (List.cons x) t

theorem filterFalse {α : Type u} (p : α → Bool) (l : List α)
    (h : ∀ x, x ∈ l → p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : p x = false := h x (.head _)
    have t : l.filter p = [] := ih (fun y hy => h y (.tail x hy))
    rw [List.filter.eq_2, e]
    exact t

end Peanlib.ScopeIco
namespace Peanlib.ScopeIco

theorem elemFalse (x : Nat) (l : List Nat) (h : x ∉ l) : List.elem x l = false := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.elem.eq_2]
    cases hy : (x == y) with
    | false => exact ih (fun hh => h (.tail y hh))
    | true =>
      have e : x = y := of_decide_eq_true hy
      exact False.elim (h (e.symm ▸ (List.Mem.head l)))
end Peanlib.ScopeIco



namespace Peanlib.ScopeIco

theorem exact_inter_separate (n m l : Nat) : List.Ico n m ∩ List.Ico m l = [] := by
  change (List.Ico n m).filter (fun x => List.elem x (List.Ico m l)) = []
  apply filterFalse
  intro x hx
  apply elemFalse
  intro hy
  exact Replay.arithmetic n m l (m-n) (l-m) x (subGraph n m) (subGraph m l) ((icoMemIndex n m x).mp hx) ((icoMemIndex m l x).mp hy)
end Peanlib.ScopeIco
#print axioms Peanlib.ScopeIco.exact_inter_separate
