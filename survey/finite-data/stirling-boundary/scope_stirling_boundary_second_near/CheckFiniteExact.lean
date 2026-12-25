import FiniteExact
example : ∀ n:Nat,Nat.stirlingSecond (n+1) n=Nat.choose (n+1) 2 := Peanlib.ScopeListSum.digits_exact_second_near
#print axioms Peanlib.ScopeListSum.digits_exact_second_near
