import FiniteExact
example : ∀ {n k:Nat},n<k→Nat.stirlingFirst n k=0 := Peanlib.ScopeListSum.digits_exact_first_eq_zero_of_lt
#print axioms Peanlib.ScopeListSum.digits_exact_first_eq_zero_of_lt
