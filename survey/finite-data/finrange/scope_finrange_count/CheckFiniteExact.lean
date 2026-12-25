import FiniteExact
example : ∀ {n : Nat} (a : Fin n), List.count a (List.finRange n)=1 := Peanlib.ScopeListSum.finrange_exact_count
#print axioms Peanlib.ScopeListSum.finrange_exact_count
