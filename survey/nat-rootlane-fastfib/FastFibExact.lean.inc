namespace Peanlib.FastFibExact
open Peanlib.Compare Peanlib.FastFibView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem exactFalse : ∀ n : Nat, Peanlib.FastFibView.cleanFastAux (Nat.bit false n) = let p := Peanlib.FastFibView.cleanFastAux n; (p.1*(2*p.2-p.1), Nat.pow p.2 2+Nat.pow p.1 2) := by
  intro n
  exact repPairEq (Nat.bit false n) _ _ (fastRep (Nat.bit false n)) (stepRep n (cleanFastAux n) false (fastRep n))

theorem exactTrue : ∀ n : Nat, Peanlib.FastFibView.cleanFastAux (Nat.bit true n) = let p := Peanlib.FastFibView.cleanFastAux n; (Nat.pow p.2 2+Nat.pow p.1 2,p.2*(2*p.1+p.2)) := by
  intro n
  exact repPairEq (Nat.bit true n) _ _ (fastRep (Nat.bit true n)) (stepRep n (cleanFastAux n) true (fastRep n))

theorem exactAux : ∀ n : Nat, Peanlib.FastFibView.cleanFastAux n=(Peanlib.Compare.fibNat n,Peanlib.Compare.fibNat (n+1)) := by
  intro n
  exact repPairEq n _ _ (fastRep n) (fun no=>no ((nFibIff Peanlib.Checked.fib_total.exportedNegative n _).mpr rfl) ((nFibIff Peanlib.Checked.fib_total.exportedNegative n.succ _).mpr rfl))

theorem exactFib : ∀ n : Nat, Peanlib.FastFibView.cleanFastFib n=Peanlib.Compare.fibNat n := by
  intro n
  have E : (cleanFastAux n).1=(fibNat n,fibNat (n+1)).1 := congrArg (fun p : Nat × Nat=>p.1) (exactAux n)
  exact E
end Peanlib.FastFibExact
#print axioms Peanlib.FastFibView.stepRep
#print axioms Peanlib.FastFibView.fastGoRep
#print axioms Peanlib.FastFibView.fastRep
#print axioms Peanlib.FastFibView.repPairEq
#print axioms Peanlib.FastFibExact.exactFalse
#print axioms Peanlib.FastFibExact.exactTrue
#print axioms Peanlib.FastFibExact.exactAux
#print axioms Peanlib.FastFibExact.exactFib
