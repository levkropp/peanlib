import FiniteExact
example : ∀ {n : Nat}, (Nat.divisorsAntidiagonalList n).Pairwise (fun p q=>q.2<p.2) := Peanlib.ScopeListSum.digits_exact_snd
#print axioms Peanlib.ScopeListSum.digits_exact_snd
