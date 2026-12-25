import FiniteExact
example : ∀ n k:Nat,Nat.stirlingSecond (n+1) (k+1)=(k+1)*Nat.stirlingSecond n (k+1)+Nat.stirlingSecond n k := Peanlib.ScopeListSum.digits_exact_second_succ_succ
#print axioms Peanlib.ScopeListSum.digits_exact_second_succ_succ
