import FiniteExact
example : ∀ n:Nat,Nat.doubleFactorial (n+1)=(n+1)*Nat.doubleFactorial (n-1) := Peanlib.ScopeListSum.digits_exact_addone
#print axioms Peanlib.ScopeListSum.digits_exact_addone
