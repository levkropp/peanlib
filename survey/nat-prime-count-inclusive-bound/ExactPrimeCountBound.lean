import ExtraExactNormalized
import Mathlib.NumberTheory.PrimeCounting
namespace Peanlib.PrimeCountBoundExact
open Peanlib.PrimeCountingView
theorem primeCounting_add_le {a k:Nat} (h0:a≠0) (h1:a≤k) (n:Nat) :
    countLE (k+n) ≤ countLE k + Peanlib.Compare.phiNat a*(n/a+1) := by
  have h:=Peanlib.StructuralExtra.exact h0 (Nat.lt_succ_of_le h1) n
  change countBelow ((k+n)+1) ≤ countBelow (k+1)+Peanlib.Compare.phiNat a*(n/a+1)
  rw [Nat.add_right_comm k n 1]
  exact h
end Peanlib.PrimeCountBoundExact
#print axioms Peanlib.PrimeCountBoundExact.primeCounting_add_le
