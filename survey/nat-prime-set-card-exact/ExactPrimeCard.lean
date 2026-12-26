import ExtraExactNormalized
import Mathlib.NumberTheory.PrimeCounting
namespace Peanlib.PrimeCardExact
open Peanlib.PrimeCountingView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def primeList (n:Nat) : List Nat := (List.range n).filter primeTest

theorem filterEq (xs : List Nat) : xs.filter primeTest=xs.filter Peanlib.Compare.primeTest := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [Peanlib.Compare.filteredHead,Peanlib.Compare.filteredHead,primeTestEq,ih]

theorem listLengthTally (n : Nat) : (primeList n).length=Peanlib.Compare.tally Peanlib.Compare.primeTest n := by
  unfold primeList
  rw [filterEq]
  exact Peanlib.Compare.tallyLength Peanlib.Compare.primeTest n []

theorem primesBelow_card_eq_primeCounting' (n:Nat) : (primeList n).length=countBelow n := by
  apply Decidable.byContradiction
  intro deny
  -- PA totality supplies a coded prefix count, read independently at the
  -- list-filter length and countP native computations.
  apply Peanlib.Checked.scope_prime_count_total.exportedNegative n
  intro z h
  have tally := Peanlib.Compare.readPrimeCount h
  have l : z=(primeList n).length := tally.trans (listLengthTally n).symm
  have r : z=countBelow n := tally.trans ((countBelowEq n).trans (Peanlib.Compare.countBelowTally n)).symm
  exact deny (l.symm.trans r)

theorem primesLE_card_eq_primeCounting (n:Nat) : (primeList (n+1)).length=countLE n :=
  primesBelow_card_eq_primeCounting' (n+1)

end Peanlib.PrimeCardExact
#print axioms Peanlib.PrimeCardExact.primesBelow_card_eq_primeCounting'
#print axioms Peanlib.PrimeCardExact.primesLE_card_eq_primeCounting
