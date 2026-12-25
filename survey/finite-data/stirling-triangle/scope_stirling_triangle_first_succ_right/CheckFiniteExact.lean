import FiniteExact
example : ∀ n k:Nat,n≠0→Nat.stirlingFirst n (k+1)=(n-1)*Nat.stirlingFirst (n-1) (k+1)+Nat.stirlingFirst (n-1) k := Peanlib.ScopeListSum.digits_exact_first_succ_right
#print axioms Peanlib.ScopeListSum.digits_exact_first_succ_right
