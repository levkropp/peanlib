import FiniteExact
example : ∀ n:Nat,Nat.stirlingFirst (n+1) n=Nat.choose (n+1) 2 := Peanlib.ScopeListSum.digits_exact_first_near
#print axioms Peanlib.ScopeListSum.digits_exact_first_near
