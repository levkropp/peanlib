import FiniteExact
example : ∀ n:Nat,Nat.superFactorial (n+1)=Nat.factorial (n+1)*Nat.superFactorial n := Peanlib.ScopeListSum.digits_exact_succ
#print axioms Peanlib.ScopeListSum.digits_exact_succ
