import FiniteExact
example : ∀ n:Nat,Nat.factorial (n+1)=Nat.doubleFactorial (n+1)*Nat.doubleFactorial n := Peanlib.ScopeListSum.digits_exact_fact
#print axioms Peanlib.ScopeListSum.digits_exact_fact
