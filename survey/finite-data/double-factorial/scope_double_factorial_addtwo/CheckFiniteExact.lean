import FiniteExact
example : ∀ n:Nat,Nat.doubleFactorial (n+2)=(n+2)*Nat.doubleFactorial n := Peanlib.ScopeListSum.digits_exact_addtwo
#print axioms Peanlib.ScopeListSum.digits_exact_addtwo
