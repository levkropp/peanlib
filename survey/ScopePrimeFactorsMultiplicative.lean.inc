namespace Peanlib.ScopeListSum

theorem appendMemLeft {p : Nat} {l : List Nat} (r : List Nat) (h : p∈l) : p∈l++r := by
  induction h with
  | head l => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail a ih

theorem appendMemRight {p : Nat} {r : List Nat} (l : List Nat) (h : p∈r) : p∈l++r := by
  induction l with
  | nil => exact h
  | cons a l ih => exact List.Mem.tail a ih

theorem factorMemNonzero {p n : Nat} (h:p∈cleanPrimeFactorsList n) : n≠0 := by
  intro e
  cases e
  have hz : p∈([] : List Nat) := Eq.mp (congrArg (fun l=>p∈l) cleanFactorsZero) h
  cases hz

end Peanlib.ScopeListSum
