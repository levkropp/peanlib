import FiniteExact
example : ∀ n k:Nat,n≠0→Nat.stirlingSecond n (k+1)=(k+1)*Nat.stirlingSecond (n-1) (k+1)+Nat.stirlingSecond (n-1) k := Peanlib.ScopeListSum.digits_exact_second_succ_right
#print axioms Peanlib.ScopeListSum.digits_exact_second_succ_right
