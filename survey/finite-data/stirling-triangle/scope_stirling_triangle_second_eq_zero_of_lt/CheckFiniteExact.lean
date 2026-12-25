import FiniteExact
example : ∀ {n k:Nat},n<k→Nat.stirlingSecond n k=0 := Peanlib.ScopeListSum.digits_exact_second_eq_zero_of_lt
#print axioms Peanlib.ScopeListSum.digits_exact_second_eq_zero_of_lt
