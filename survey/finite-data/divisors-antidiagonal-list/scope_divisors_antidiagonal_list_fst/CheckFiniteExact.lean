import FiniteExact
example : ∀ {n : Nat}, (Nat.divisorsAntidiagonalList n).Pairwise (fun p q=>p.1<q.1) := Peanlib.ScopeListSum.digits_exact_fst
#print axioms Peanlib.ScopeListSum.digits_exact_fst
