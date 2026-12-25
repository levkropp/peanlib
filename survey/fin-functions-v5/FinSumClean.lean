import FinCountClean
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
namespace Peanlib.FinSumClean
open Peanlib.FinCountClean
def sumFold (l:List Nat) : Nat := l.foldr Nat.add 0
def tailSum {n:Nat} (t:Fin n→Nat) (i:Nat) : Nat :=
  sumFold (((List.finRange n).filter (fun j=>decide (i≤j.val))).map t)
def extendTerm {n:Nat} (t:Fin n→Nat) (i j:Nat) : Nat :=
  if h:j<n then if i≤j then t ⟨j,h⟩ else 0 else 0
theorem sumStep {n:Nat} (t:Fin n→Nat) (i:Nat) (j:Fin n) (l:List (Fin n)) :
    sumFold (((j::l).filter (fun k=>decide (i≤k.val))).map t) =
      (if i≤j.val then t j else 0) + sumFold ((l.filter (fun k=>decide (i≤k.val))).map t) := by
  change sumFold ((match decide (i≤j.val) with | true=>j::l.filter (fun k=>decide (i≤k.val)) | false=>l.filter (fun k=>decide (i≤k.val))).map t)=_
  by_cases h:i≤j.val
  · have he := decide_eq_true h
    rw [he,if_pos h]
    rfl
  · have he := decide_eq_false h
    rw [he,if_neg h]
    exact (Nat.zero_add _).symm
theorem foldSum {n:Nat} (t:Fin n→Nat) (i k:Nat) (hk:k≤n) (l:List (Fin n)) :
    sumFold (((Fin.foldr.loop n List.cons k hk l).filter (fun j=>decide (i≤j.val))).map t) =
      tally (extendTerm t i) k + sumFold ((l.filter (fun j=>decide (i≤j.val))).map t) := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change sumFold (((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun j=>decide (i≤j.val))).map t)=_
    rw [ih (Nat.le_of_lt hk),sumStep]
    change tally (extendTerm t i) k + ((if i≤k then t ⟨k,hk⟩ else 0) + _) = (tally (extendTerm t i) k + extendTerm t i k)+_
    have e : extendTerm t i k=(if i≤k then t ⟨k,hk⟩ else 0) := dif_pos hk
    rw [e]
    exact (Nat.add_assoc _ _ _).symm
theorem tailTally {n:Nat} (t:Fin n→Nat) (i:Nat) : tailSum t i=tally (extendTerm t i) n :=
  (foldSum t i n (Nat.le_refl n) []).trans (Nat.add_zero _)
end Peanlib.FinSumClean
#print axioms Peanlib.FinSumClean.tailSum
#print axioms Peanlib.FinSumClean.sumStep
#print axioms Peanlib.FinSumClean.foldSum
#print axioms Peanlib.FinSumClean.tailTally
theorem sumRawTest {n m:Nat} (t:Fin n→Nat) (j:Fin m) : Fin.accumulate n m t j=Peanlib.FinSumClean.tailSum t j.val := rfl
