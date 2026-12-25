import FiniteExact
example : ∀ {n : Nat} {a : Nat × Nat}, (a.swap∈Nat.divisorsAntidiagonalList n ↔ a∈Nat.divisorsAntidiagonalList n) := Peanlib.ScopeListSum.digits_exact_swap
#print axioms Peanlib.ScopeListSum.digits_exact_swap
