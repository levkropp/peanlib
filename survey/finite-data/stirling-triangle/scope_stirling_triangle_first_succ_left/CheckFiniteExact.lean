import FiniteExact
example : ∀ n k:Nat,k≠0→Nat.stirlingFirst (n+1) k=n*Nat.stirlingFirst n k+Nat.stirlingFirst n (k-1) := Peanlib.ScopeListSum.digits_exact_first_succ_left
#print axioms Peanlib.ScopeListSum.digits_exact_first_succ_left
