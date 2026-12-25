import FiniteExact
example : ∀ {n : Nat} {p : Nat × Nat}, (p∈Nat.divisorsAntidiagonalList n ↔ p.1*p.2=n ∧ n≠0) := Peanlib.ScopeListSum.digits_exact_mem
#print axioms Peanlib.ScopeListSum.digits_exact_mem
