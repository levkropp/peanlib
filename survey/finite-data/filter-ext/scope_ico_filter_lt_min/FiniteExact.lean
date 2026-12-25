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

theorem consMem {α : Type u} {x a : α} {l : List α} (h : x ∈ a::l) : x = a ∨ x ∈ l := by
  cases h with
  | head _ => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem singletonMem (x a : Nat) : x ∈ [a] ↔ x = a := by
  constructor
  · intro h
    cases consMem h with
    | inl e => exact e
    | inr h => cases h
  · intro h; cases h; exact .head []

theorem filterMem {α : Type u} (p : α → Bool) (l : List α) (x : α) :
    x ∈ l.filter p ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    rw [List.filter.eq_2]
    cases e : p a with
    | false =>
      constructor
      · intro h
        let ⟨hm,ht⟩ := ih.mp h
        exact ⟨.tail a hm,ht⟩
      · intro h
        cases consMem h.1 with
        | inl q => exact False.elim (Bool.noConfusion (e.symm.trans (q ▸ h.2)))
        | inr h' => exact ih.mpr ⟨h',h.2⟩
    | true =>
      constructor
      · intro h
        cases consMem h with
        | inl q => exact ⟨q.symm ▸ (.head l), q.symm ▸ e⟩
        | inr h' =>
          let ⟨hm,ht⟩ := ih.mp h'
          exact ⟨.tail a hm,ht⟩
      · intro h
        cases consMem h.1 with
        | inl q => exact q.symm ▸ (.head (l.filter p))
        | inr h' => exact .tail a (ih.mpr ⟨h',h.2⟩)

theorem filterPairwise {α : Type u} {R : α → α → Prop} (p : α → Bool) (l : List α)
    (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have p' := List.pairwise_cons.mp h
    rw [List.filter.eq_2]
    cases e : p a with
    | false => exact ih p'.2
    | true => exact .cons (fun x hx => p'.1 x ((filterMem p l x).mp hx).1) (ih p'.2)

theorem sortedEq (l r : List Nat) (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (h : ∀ x : Nat, x ∈ l ↔ x ∈ r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (by have z : b ∈ ([] : List Nat) := (h b).mpr (.head r); cases z)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (by have z : a ∈ ([] : List Nat) := (h a).mp (.head l); cases z)
    | cons b r =>
      have p := List.pairwise_cons.mp hl
      have q := List.pairwise_cons.mp hr
      have e : a=b := by
        cases consMem ((h a).mp (.head l)) with
        | inl ha => exact ha
        | inr ha =>
          cases consMem ((h b).mpr (.head r)) with
          | inl hb => exact hb.symm
          | inr hb => exact False.elim (Nat.lt_asymm (p.1 b hb) (q.1 a ha))
      subst b
      have t : l=r := ih r p.2 q.2 (fun x =>
        ⟨fun hx => (consMem ((h x).mp (.tail a hx))).elim
          (fun he => False.elim (Nat.lt_irrefl a (he ▸ p.1 x hx))) id,
         fun hx => (consMem ((h x).mpr (.tail a hx))).elim
          (fun he => False.elim (Nat.lt_irrefl a (he ▸ q.1 x hx))) id⟩)
      exact congrArg (List.cons a) t

theorem icoOrder (a b : Nat) : (List.Ico a b).Pairwise (· < ·) := by
  apply pairwiseFromIndex
  intro i j hi hj hij
  rw [icoIndex a b i hi, icoIndex a b j hj]
  exact Nat.add_lt_add_left hij a

theorem filterLTGraph (a b c x : Nat) : x ∈ (List.Ico a b).filter (fun y => y<c) ↔
    (∃ i : Nat, i < b-a ∧ x=a+i) ∧ x<c := by
  constructor
  · intro h
    have t := (filterMem (fun y => decide (y<c)) (List.Ico a b) x).mp h
    exact ⟨(icoMemIndex a b x).mp t.1, of_decide_eq_true t.2⟩
  · intro h
    exact (filterMem (fun y => decide (y<c)) (List.Ico a b) x).mpr ⟨(icoMemIndex a b x).mpr h.1, decide_eq_true h.2⟩

theorem filterLEGraph (a b c x : Nat) : x ∈ (List.Ico a b).filter (fun y => c≤y) ↔
    (∃ i : Nat, i < b-a ∧ x=a+i) ∧ c≤x := by
  constructor
  · intro h
    have t := (filterMem (fun y => decide (c≤y)) (List.Ico a b) x).mp h
    exact ⟨(icoMemIndex a b x).mp t.1, of_decide_eq_true t.2⟩
  · intro h
    exact (filterMem (fun y => decide (c≤y)) (List.Ico a b) x).mpr ⟨(icoMemIndex a b x).mpr h.1, decide_eq_true h.2⟩

theorem filterLEBelowGraph (a b c x : Nat) : x ∈ (List.Ico a b).filter (fun y => y≤c) ↔
    (∃ i : Nat, i < b-a ∧ x=a+i) ∧ x≤c := by
  constructor
  · intro h
    have t := (filterMem (fun y => decide (y≤c)) (List.Ico a b) x).mp h
    exact ⟨(icoMemIndex a b x).mp t.1, of_decide_eq_true t.2⟩
  · intro h
    exact (filterMem (fun y => decide (y≤c)) (List.Ico a b) x).mpr ⟨(icoMemIndex a b x).mpr h.1, decide_eq_true h.2⟩

theorem minGraph (a b : Nat) : (a≤b → min a b = a) ∧ (b≤a → min a b = b) := by
  refine ⟨Nat.min_eq_left, ?_⟩
  intro h
  rw [Nat.min_def]
  by_cases h' : a≤b
  · exact (if_pos h').trans (Nat.le_antisymm h' h)
  · exact if_neg h'

theorem maxGraph (a b : Nat) : (a≤b → max a b = b) ∧ (b≤a → max a b = a) := by
  refine ⟨Nat.max_eq_right, ?_⟩
  intro h
  rw [Nat.max_def]
  by_cases h' : a≤b
  · exact (if_pos h').trans (Nat.le_antisymm h h')
  · exact if_neg h'

end Peanlib.ScopeIco


namespace Peanlib.ScopeIco

theorem exact_filter_lt_min (n m l : Nat) : ((List.Ico n m).filter fun x => x < l) = List.Ico n (min m l) := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact icoOrder n (min m l)
  · intro x
    have p := Replay.arithmetic n m l (m-n) (min m l-n) (min m l) x (subGraph n m) (minGraph m l) (subGraph n (min m l))
    exact (filterLTGraph n m l x).trans (Iff.trans ⟨p.1,p.2⟩ (icoMemIndex n (min m l) x).symm)
end Peanlib.ScopeIco
#print axioms Peanlib.ScopeIco.exact_filter_lt_min
