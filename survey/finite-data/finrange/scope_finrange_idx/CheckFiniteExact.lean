import FiniteExact
example : ∀ {n : Nat} (a : Fin n), List.idxOf a (List.finRange n)=a.val := Peanlib.ScopeListSum.finrange_exact_idx
#print axioms Peanlib.ScopeListSum.finrange_exact_idx
