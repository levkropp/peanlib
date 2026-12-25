import FinPredicateSupport
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinCountClean
open Peanlib.FinPredicate
def count {n:Nat} (p:Fin n→Prop) [DecidablePred p] : Nat :=
  ((List.finRange n).filter (fun i => decide (p i))).length
def tally (f:Nat→Nat) : Nat→Nat
  | 0 => 0
  | k+1 => tally f k + f k
theorem filterStep {α:Type} (p:α→Bool) (a:α) (l:List α) :
    ((a::l).filter p).length=(if p a=true then 1 else 0)+(l.filter p).length := by
  change (match p a with | true => a::l.filter p | false => l.filter p).length=_
  cases h:p a with
  | false => rfl
  | true => exact (Nat.one_add _).symm
theorem foldCount {n:Nat} (p:Fin n→Prop) [DecidablePred p] (k:Nat) (hk:k≤n) (l:List (Fin n)) :
    ((Fin.foldr.loop n List.cons k hk l).filter (fun i=>decide (p i))).length =
      tally (extendP p) k + (l.filter (fun i=>decide (p i))).length := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change ((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun i=>decide (p i))).length = _
    rw [ih (Nat.le_of_lt hk),filterStep]
    change tally (extendP p) k + ((if decide (p ⟨k,hk⟩)=true then 1 else 0) + (l.filter (fun i=>decide (p i))).length)
      = (tally (extendP p) k + extendP p k) + (l.filter (fun i=>decide (p i))).length
    have he : extendP p k=(if p ⟨k,hk⟩ then 1 else 0) := dif_pos hk
    rw [he]
    by_cases h:p ⟨k,hk⟩
    · rw [if_pos h,if_pos (decide_eq_true h)]
      exact (Nat.add_assoc _ _ _).symm
    · have hb : ¬decide (p ⟨k,hk⟩)=true := fun e=>h (of_decide_eq_true e)
      rw [if_neg h,if_neg hb]
      exact (Nat.add_assoc _ _ _).symm
theorem countTally {n:Nat} (p:Fin n→Prop) [DecidablePred p] : count p=tally (extendP p) n :=
  (foldCount p n (Nat.le_refl n) []).trans (Nat.add_zero _)
end Peanlib.FinCountClean
#print axioms Peanlib.FinCountClean.count
#print axioms Peanlib.FinCountClean.foldCount
#print axioms Peanlib.FinCountClean.countTally
theorem countRawTest {n:Nat} (p:Fin n→Prop) [DecidablePred p] :
    Finset.card (Finset.univ.filter p)=Peanlib.FinCountClean.count p := rfl
