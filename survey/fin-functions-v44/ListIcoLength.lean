import ListUnitShape
import Mathlib.Data.List.Intervals
namespace Peanlib.ListIcoLength
open Peanlib.FinCountClean
open Peanlib.ListUnitShape
theorem rangeShape (a n:Nat) : (List.range' a n).length=tally unit n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (a+1))
theorem icoLength (cert:Peanlib.FinSumClean.Cert) (n m:Nat) : (List.Ico n m).length=m-n :=
  (rangeShape n (m-n)).trans (unitIdentity cert _)
end Peanlib.ListIcoLength
#print axioms Peanlib.ListIcoLength.rangeShape
#print axioms Peanlib.ListIcoLength.icoLength
