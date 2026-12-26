import RoughReciprocalFullNative
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic
namespace Peanlib.RoughReciprocalFullSemantic
open Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph Peanlib.RoughReciprocalFullNative
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

-- Actual source Finset cardinal agrees with the explicit rough-prefix trace.
theorem roughTraceActual (k n:Nat) : roughTrace k n=(Nat.roughNumbersUpTo n k).card := by
  induction n with
  | zero=>simp [roughTrace,Nat.roughNumbersUpTo,Finset.filter_singleton]
  | succ n ih=>
    let _ : DecidablePred (RoughCond k) := roughCondDecision k
    have ih' : roughTrace k n=((Finset.range (n+1)).filter (RoughCond k)).card := ih
    have notMem : n+1∉(Finset.range (n+1)).filter (RoughCond k) :=
      fun h=>Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    change roughNext k (n+1) (roughTrace k n)=((Finset.range (n+1+1)).filter (RoughCond k)).card
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h:RoughCond k (n+1)
    · rw [if_pos h,Finset.card_insert_of_notMem notMem]
      unfold roughNext; rw [if_pos h,ih']
    · rw [if_neg h]
      unfold roughNext; rw [if_neg h,ih']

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

-- Retain the literal raw Finset sum, and separately verify its actual
-- finite selected-prime interpretation rather than claiming List.sum defeq.
theorem rawPrimeEq (N k:Nat) :
    (N+1).primesBelow \ k.primesBelow=selectedSet k (N+1) := by
  ext p
  rw [Finset.mem_sdiff,Nat.mem_primesBelow,Nat.mem_primesBelow]
  change (p<N+1∧p.Prime)∧¬(p<k∧p.Prime) ↔ p∈(Finset.range (N+1)).filter (Selected k)
  rw [Finset.mem_filter,Finset.mem_range]
  change (p<N+1∧p.Prime)∧¬(p<k∧p.Prime) ↔ p<N+1∧k≤p∧factorPrime p
  constructor
  · intro h
    exact ⟨h.1.1,Nat.le_of_not_gt (fun lt=>h.2 ⟨lt,h.1.2⟩),h.1.2⟩
  · intro h
    exact ⟨⟨h.1,h.2.2⟩,fun z=>Nat.not_lt_of_ge h.2.1 z.1⟩

-- Literal actual original full Mathlib source proposition.
abbrev RawFullTarget : Prop := ∀ N k:Nat,
  ((Nat.roughNumbersUpTo N k).card:ℝ) ≤ (N:ℝ) * ((N+1).primesBelow \ k.primesBelow).sum (fun p=>(1:ℝ)/(p:ℝ))

theorem atEquivalence (N k:Nat) :
    ((Nat.roughNumbersUpTo N k).card:ℝ) ≤ (N:ℝ) * ((N+1).primesBelow \ k.primesBelow).sum (fun p=>(1:ℝ)/(p:ℝ)) ↔
    roughTrace k N*denTrace k (N+1)≤N*numTrace k (N+1) := by
  rw [←roughTraceActual k N,rawPrimeEq]
  change (roughTrace k N:ℝ) ≤ (N:ℝ)*realSelected k (N+1) ↔ _
  rw [realSelectedTrace,←mul_div_assoc]
  have hD:(0:ℝ)<(denTrace k (N+1):ℝ) := by exact_mod_cast denPositive k (N+1)
  constructor
  · intro h
    exact_mod_cast (le_div_iff₀ hD).mp h
  · intro h
    apply (le_div_iff₀ hD).mpr
    exact_mod_cast h

theorem rawToCoded : RawFullTarget→FullTarget :=
  fun h=>nativeToGraph (fun N k=>(atEquivalence N k).mp (h N k))
theorem codedToRaw : FullTarget→RawFullTarget :=
  fun h N k=>(atEquivalence N k).mpr (graphToNative h N k)
theorem fullEquivalence : RawFullTarget ↔ FullTarget := ⟨rawToCoded,codedToRaw⟩
end Peanlib.RoughReciprocalFullSemantic
#print axioms Peanlib.RoughReciprocalFullGraph.codedFullRough
#print axioms Peanlib.RoughReciprocalFullSemantic.rawToCoded
#print axioms Peanlib.RoughReciprocalFullSemantic.codedToRaw
#print axioms Peanlib.RoughReciprocalFullSemantic.fullEquivalence

