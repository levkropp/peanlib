import CompareTagExact
import Mathlib.Order.SuccPred.IntervalSucc
namespace Peanlib.CloudIntervalPaths
open Peanlib.CompareTagExact Order
universe u v
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {A:Type u} {B:Type v} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
private theorem tri (i j:A) : i<j∨i=j∨j<i := by
  cases h:cmp i j with
  | lt=>exact Or.inl ((cmpLtIffCF i j).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF i j).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF i j).mp h))
-- Explicit pointwise subset/empty semantics of disjointness, rather than
-- invoking the arbitrary-set extensionality-bearing instance proof.
def PairDisj (I:A→B→Prop) : Prop :=
  ∀ ⦃i j:A⦄, i≠j → ∀ ⦃s:B→Prop⦄, (∀ ⦃x:B⦄,s x→I i x) → (∀ ⦃x:B⦄,s x→I j x) → ∀ ⦃x:B⦄,s x→False
private theorem pairOfSeparated (I:A→B→Prop) (sep:∀ {i j},i<j→∀ x,I i x→I j x→False) :
    PairDisj I := by
  intro i j h s hs ht x hx
  obtain hlt|eq|hgt:=tri i j
  · exact sep hlt x (hs hx) (ht hx)
  · exact h eq
  · exact sep hgt x (ht hx) (hs hx)
section Helpers
variable [Preorder B]
private theorem fwdOC (L R:A→B) (h:∀ {i j},i<j→R i≤L j) :
    PairDisj (fun i x=>L i<x∧x≤R i) :=
  pairOfSeparated _ (fun e _ p q=>not_le_of_gt q.1 (le_trans p.2 (h e)))
private theorem fwdCO (L R:A→B) (h:∀ {i j},i<j→R i≤L j) :
    PairDisj (fun i x=>L i≤x∧x<R i) :=
  pairOfSeparated _ (fun e _ p q=>not_le_of_gt p.2 (le_trans (h e) q.1))
private theorem fwdOO (L R:A→B) (h:∀ {i j},i<j→R i≤L j) :
    PairDisj (fun i x=>L i<x∧x<R i) :=
  pairOfSeparated _ (fun e _ p q=>not_le_of_gt q.1 (le_trans (le_of_lt p.2) (h e)))
private theorem revOC (L R:A→B) (h:∀ {i j},i<j→R j≤L i) :
    PairDisj (fun i x=>L i<x∧x≤R i) :=
  pairOfSeparated _ (fun e _ p q=>not_le_of_gt p.1 (le_trans q.2 (h e)))
private theorem revCO (L R:A→B) (h:∀ {i j},i<j→R j≤L i) :
    PairDisj (fun i x=>L i≤x∧x<R i) :=
  pairOfSeparated _ (fun e _ p q=>not_le_of_gt q.2 (le_trans (h e) p.1))
private theorem revOO (L R:A→B) (h:∀ {i j},i<j→R j≤L i) :
    PairDisj (fun i x=>L i<x∧x<R i) :=
  pairOfSeparated _ (fun e _ p q=>not_le_of_gt p.1 (le_trans (le_of_lt q.2) (h e)))
end Helpers
section Succ
variable [SuccOrder A] [Preorder B] {f:A→B}
theorem monoSuccOC (hf:Monotone f) : PairDisj (fun i x=>f i<x∧x≤f (succ i)) :=
  fwdOC f (fun i=>f (succ i)) (fun e=>hf (SuccOrder.succ_le_of_lt e))
theorem monoSuccCO (hf:Monotone f) : PairDisj (fun i x=>f i≤x∧x<f (succ i)) :=
  fwdCO f (fun i=>f (succ i)) (fun e=>hf (SuccOrder.succ_le_of_lt e))
theorem monoSuccOO (hf:Monotone f) : PairDisj (fun i x=>f i<x∧x<f (succ i)) :=
  fwdOO f (fun i=>f (succ i)) (fun e=>hf (SuccOrder.succ_le_of_lt e))
theorem antiSuccOC (hf:Antitone f) : PairDisj (fun i x=>f (succ i)<x∧x≤f i) :=
  revOC (fun i=>f (succ i)) f (fun e=>hf (SuccOrder.succ_le_of_lt e))
theorem antiSuccCO (hf:Antitone f) : PairDisj (fun i x=>f (succ i)≤x∧x<f i) :=
  revCO (fun i=>f (succ i)) f (fun e=>hf (SuccOrder.succ_le_of_lt e))
theorem antiSuccOO (hf:Antitone f) : PairDisj (fun i x=>f (succ i)<x∧x<f i) :=
  revOO (fun i=>f (succ i)) f (fun e=>hf (SuccOrder.succ_le_of_lt e))
end Succ
section Pred
variable [PredOrder A] [Preorder B] {f:A→B}
theorem monoPredOC (hf:Monotone f) : PairDisj (fun i x=>f (pred i)<x∧x≤f i) :=
  fwdOC (fun i=>f (pred i)) f (fun e=>hf (PredOrder.le_pred_of_lt e))
theorem monoPredCO (hf:Monotone f) : PairDisj (fun i x=>f (pred i)≤x∧x<f i) :=
  fwdCO (fun i=>f (pred i)) f (fun e=>hf (PredOrder.le_pred_of_lt e))
theorem monoPredOO (hf:Monotone f) : PairDisj (fun i x=>f (pred i)<x∧x<f i) :=
  fwdOO (fun i=>f (pred i)) f (fun e=>hf (PredOrder.le_pred_of_lt e))
theorem antiPredOC (hf:Antitone f) : PairDisj (fun i x=>f i<x∧x≤f (pred i)) :=
  revOC f (fun i=>f (pred i)) (fun e=>hf (PredOrder.le_pred_of_lt e))
theorem antiPredCO (hf:Antitone f) : PairDisj (fun i x=>f i≤x∧x<f (pred i)) :=
  revCO f (fun i=>f (pred i)) (fun e=>hf (PredOrder.le_pred_of_lt e))
theorem antiPredOO (hf:Antitone f) : PairDisj (fun i x=>f i<x∧x<f (pred i)) :=
  revOO f (fun i=>f (pred i)) (fun e=>hf (PredOrder.le_pred_of_lt e))
end Pred
end Peanlib.CloudIntervalPaths
#print axioms Peanlib.CloudIntervalPaths.monoSuccOC
#print axioms Peanlib.CloudIntervalPaths.monoSuccCO
#print axioms Peanlib.CloudIntervalPaths.monoSuccOO
#print axioms Peanlib.CloudIntervalPaths.antiSuccOC
#print axioms Peanlib.CloudIntervalPaths.antiSuccCO
#print axioms Peanlib.CloudIntervalPaths.antiSuccOO
#print axioms Peanlib.CloudIntervalPaths.monoPredOC
#print axioms Peanlib.CloudIntervalPaths.monoPredCO
#print axioms Peanlib.CloudIntervalPaths.monoPredOO
#print axioms Peanlib.CloudIntervalPaths.antiPredOC
#print axioms Peanlib.CloudIntervalPaths.antiPredCO
#print axioms Peanlib.CloudIntervalPaths.antiPredOO
