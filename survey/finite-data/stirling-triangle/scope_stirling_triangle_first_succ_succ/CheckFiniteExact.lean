import FiniteExact
example : ∀ n k:Nat,Nat.stirlingFirst (n+1) (k+1)=n*Nat.stirlingFirst n (k+1)+Nat.stirlingFirst n k := Peanlib.ScopeListSum.digits_exact_first_succ_succ
#print axioms Peanlib.ScopeListSum.digits_exact_first_succ_succ
