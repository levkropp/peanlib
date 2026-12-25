import FiniteExact
example : ∀ n k:Nat,k≠0→Nat.stirlingSecond (n+1) k=k*Nat.stirlingSecond n k+Nat.stirlingSecond n (k-1) := Peanlib.ScopeListSum.digits_exact_second_succ_left
#print axioms Peanlib.ScopeListSum.digits_exact_second_succ_left
