import HalfReciprocalFullNative
import RoughReciprocalFullSemantic
namespace Peanlib.HalfReciprocalFullSemantic
open Peanlib.HalfReciprocalFullGraph Peanlib.HalfReciprocalFullNative
open Peanlib.RoughReciprocalFullNative Peanlib.RoughReciprocalFullSemantic
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

-- Literal original whole Mathlib source, with its finite real rational sum.
abbrev RawHalfTarget : Prop := ∀ k:Nat,
  (1/2:ℝ) ≤ ((4^(k.primesBelow.card+1)).succ.primesBelow \ k.primesBelow).sum (fun p=>(1:ℝ)/(p:ℝ))

theorem atHalfEquiv (k:Nat) :
    (1/2:ℝ) ≤ ((4^(k.primesBelow.card+1)).succ.primesBelow \ k.primesBelow).sum (fun p=>(1:ℝ)/(p:ℝ)) ↔
    denTrace k (rawN k+1)≤numTrace k (rawN k+1)+numTrace k (rawN k+1) := by
  change (1/2:ℝ)≤((rawN k+1).primesBelow \ k.primesBelow).sum (fun p=>(1:ℝ)/(p:ℝ)) ↔ _
  rw [rawPrimeEq]
  change (1/2:ℝ)≤realSelected k (rawN k+1) ↔ _
  rw [realSelectedTrace]
  have hD:(0:ℝ)<(denTrace k (rawN k+1):ℝ) := by exact_mod_cast denPositive k (rawN k+1)
  constructor
  · intro h
    have hh := (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hD).mp h
    have q : (denTrace k (rawN k+1):ℝ) ≤ (numTrace k (rawN k+1):ℝ)+(numTrace k (rawN k+1):ℝ) := by linarith
    exact_mod_cast q
  · intro h
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hD).mpr
    have q : (denTrace k (rawN k+1):ℝ) ≤ (numTrace k (rawN k+1):ℝ)+(numTrace k (rawN k+1):ℝ) := by exact_mod_cast h
    linarith

theorem rawToCoded : RawHalfTarget→FullHalfTarget :=
  fun h=>nativeToGraphHalf (fun k=>(atHalfEquiv k).mp (h k))
theorem codedToRaw : FullHalfTarget→RawHalfTarget :=
  fun h k=>(atHalfEquiv k).mpr (graphToNativeHalf h k)
theorem fullEquivalence : RawHalfTarget ↔ FullHalfTarget := ⟨rawToCoded,codedToRaw⟩
end Peanlib.HalfReciprocalFullSemantic
#print axioms Peanlib.HalfReciprocalFullGraph.codedFullHalf
#print axioms Peanlib.HalfReciprocalFullSemantic.rawToCoded
#print axioms Peanlib.HalfReciprocalFullSemantic.codedToRaw
#print axioms Peanlib.HalfReciprocalFullSemantic.fullEquivalence
