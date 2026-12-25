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


