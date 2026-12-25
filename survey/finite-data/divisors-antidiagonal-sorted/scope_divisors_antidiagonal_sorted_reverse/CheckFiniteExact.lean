import FiniteExact
example : ∀ n : Nat, (Nat.divisorsAntidiagonalList n).reverse=(Nat.divisorsAntidiagonalList n).map Prod.swap := Peanlib.ScopeListSum.digits_exact_reverse
#print axioms Peanlib.ScopeListSum.digits_exact_reverse
