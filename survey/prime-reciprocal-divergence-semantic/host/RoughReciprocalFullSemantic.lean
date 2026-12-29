import RoughReciprocalFullNative
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
namespace Peanlib.RoughReciprocalFullSemantic
open Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph Peanlib.RoughReciprocalFullNative
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def selectedSet (k L:Nat) : Finset Nat :=
  let _ : DecidablePred (Selected k) := selectDecision k
  (Finset.range L).filter (Selected k)
noncomputable def realSelected (k L:Nat) : ℝ :=
  (selectedSet k L).sum (fun p=>(1:ℝ)/(p:ℝ))

theorem selectedSetStep (k L:Nat) :
    selectedSet k (L+1)=@ite (Finset Nat) (Selected k L) (selectDecision k L)
      (insert L (selectedSet k L)) (selectedSet k L) := by
  unfold selectedSet
  rw [Finset.range_add_one,Finset.filter_insert]

theorem denPositive (k L:Nat) : 0<denTrace k L := by
  induction L with
  | zero=>exact Nat.zero_lt_succ _
  | succ L ih=>
    let _ : Decidable (Selected k L) := selectDecision k L
    by_cases h:Selected k L
    · have hp : 0<L := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower L h.2)
      change 0<denNext k L (denTrace k L)
      unfold denNext; rw [if_pos h]
      exact Nat.mul_pos hp ih
    · change 0<denNext k L (denTrace k L)
      unfold denNext; rw [if_neg h]
      exact ih

theorem realSelectedTrace (k L:Nat) :
    realSelected k L=(numTrace k L:ℝ)/(denTrace k L:ℝ) := by
  induction L with
  | zero=>norm_num [realSelected,selectedSet,numTrace,denTrace]
  | succ L ih=>
    let _ : Decidable (Selected k L) := selectDecision k L
    have notMem : L∉selectedSet k L :=
      fun h=>Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    by_cases h:Selected k L
    · have hp : (L:ℝ)≠0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower L h.2)))
      have hd : (denTrace k L:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (denPositive k L))
      unfold realSelected
      rw [selectedSetStep,if_pos h,Finset.sum_insert notMem]
      change (1:ℝ)/(L:ℝ)+realSelected k L =
        (numNext k L (denTrace k L) (numTrace k L):ℝ)/(denNext k L (denTrace k L):ℝ)
      rw [ih]
      unfold numNext denNext
      rw [if_pos h,if_pos h]
      push_cast
      field_simp
      <;> ring
    · unfold realSelected
      rw [selectedSetStep,if_neg h]
      change realSelected k L=
        (numNext k L (denTrace k L) (numTrace k L):ℝ)/(denNext k L (denTrace k L):ℝ)
      rw [ih]
      unfold numNext denNext; rw [if_neg h,if_neg h]


end Peanlib.RoughReciprocalFullSemantic
