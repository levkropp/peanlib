namespace Peanlib.PrimeCountingView
open Peanlib.Compare

def primeTest (n : Nat) : Bool := @decide (Peanlib.MathlibView.prime n) (Peanlib.FactorizationView.primeDecision n)
def countBelow (n : Nat) : Nat := (List.range n).countP primeTest
def countLE (n : Nat) : Nat := countBelow n.succ

theorem primeTestEq (n : Nat) : primeTest n=Peanlib.Compare.primeTest n := by
  unfold primeTest Peanlib.Compare.primeTest Peanlib.FactorizationView.primeDecision Peanlib.ValuationView.primeDecision
  cases Peanlib.ValuationView.boundDecision n <;> rfl

theorem listCountEq (l : List Nat) : l.countP primeTest = l.countP Peanlib.Compare.primeTest := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [countPCons,countPCons,ih,primeTestEq]

theorem countBelowEq (n : Nat) : countBelow n=Peanlib.Compare.countBelow n := listCountEq (List.range n)
theorem countLEEq (n : Nat) : countLE n=Peanlib.Compare.countLE n := countBelowEq n.succ

end Peanlib.PrimeCountingView
