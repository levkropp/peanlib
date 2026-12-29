import RoughReciprocalFullSemantic
namespace Peanlib.PrimeReciprocalDivergence
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph Peanlib.RoughReciprocalFullNative Peanlib.RoughReciprocalFullSemantic
open Set Filter
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

-- Literal whole source type at Mathlib commit 0df444a...
noncomputable abbrev rawTerm : Nat → ℝ := Set.indicator {p : Nat | p.Prime} (fun n : Nat => (1 : ℝ) / n)
abbrev RawTarget : Prop := ¬ Summable rawTerm
abbrev CodedTarget : Prop := ∀ m : Nat, NEx fun L => NEx fun a => NEx fun b =>
  NEx fun c => NEx fun d => NEx fun D => NEx fun W =>
    NPair (WeightGraph 0 L a b c d D W) (NPair (NLt 0 D) (NLe (m*D) W))


theorem rawNonneg (n : Nat) : 0 ≤ rawTerm n :=
  indicator_nonneg (fun p _ => by positivity) _
theorem sumEq (L : Nat) : realSelected 0 L = ∑ p ∈ Finset.range L, rawTerm p := by
  classical
  unfold realSelected selectedSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.Prime
  · have sel : Selected 0 p := ⟨Nat.zero_le _, show Peanlib.ScopeListSum.factorPrime p from h⟩
    rw [if_pos sel]
    exact (indicator_of_mem h (fun n : Nat => (1 : ℝ) / n)).symm
  · have no : ¬ Selected 0 p := fun S => h S.2
    rw [if_neg no]
    exact (indicator_of_notMem h (fun n : Nat => (1 : ℝ) / n)).symm

def nWitness {P : Nat → Prop} (n : Nat) (h : P n) : NEx P := fun no => no n h

-- Raw-to-coded is proved from the *assumed raw statement*, not coded.
-- The only PA proof import here is the independent canonical beta append law.
theorem rawToCoded : RawTarget → CodedTarget := by
  intro H m no
  have div := (not_summable_iff_tendsto_nat_atTop_of_nonneg rawNonneg).mp H
  obtain ⟨L, -, hL⟩ := exists_lt_of_tendsto_atTop div 0 (m : ℝ)
  have hR : (m : ℝ) ≤ (numTrace 0 L : ℝ) / (denTrace 0 L : ℝ) := by
    rw [← realSelectedTrace, sumEq]
    exact le_of_lt hL
  have hpos : 0 < (denTrace 0 L : ℝ) := by exact_mod_cast denPositive 0 L
  have hNat : m*denTrace 0 L ≤ numTrace 0 L := by
    exact_mod_cast (le_div_iff₀ hpos).mp hR
  apply tableExists certAppend (denTrace 0) (L+1)
  intro a ta
  apply ta
  intro b td
  apply tableExists certAppend (numTrace 0) (L+1)
  intro c tc
  apply tc
  intro d tw
  exact no L <| nWitness a <| nWitness b <| nWitness c <| nWitness d <|
    nWitness (denTrace 0 L) <| nWitness (numTrace 0 L) <|
    pBoth (weightGraphTable 0 L a b c d td tw)
      (pBoth ((nLtIff _ _).mpr (denPositive 0 L)) ((nLeIff _ _).mpr hNat))

-- Coded-to-raw starts only from assumed coded unbounded sum data and
-- derives a contradiction with any summability witness and its finite-sum bound.
theorem codedToRaw : CodedTarget → RawTarget := by
  intro H hs
  obtain ⟨m, hm⟩ := exists_nat_gt (∑' n, rawTerm n)
  apply H m
  intro L hL
  apply hL
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro c hc
  apply hc
  intro d hd
  apply hd
  intro D hD
  apply hD
  intro W h
  have g : WeightGraph 0 L a b c d D W := pLeft h
  have pos : NLt 0 D := pLeft (pRight h)
  have bnd : NLe (m*D) W := pRight (pRight h)
  have e := weightCorrect g
  have Dpos : (0:ℝ) < (D:ℝ) := by exact_mod_cast (nLtIff _ _).mp pos
  have cross : (m:ℝ)*(D:ℝ) ≤ (W:ℝ) := by exact_mod_cast (nLeIff _ _).mp bnd
  have bsum : (m : ℝ) ≤ ∑ p ∈ Finset.range L, rawTerm p := by
    rw [← sumEq, realSelectedTrace, ← e.1, ← e.2]
    exact (le_div_iff₀ Dpos).mpr cross
  exact (not_le_of_gt hm) (bsum.trans (hs.sum_le_tsum (Finset.range L) (fun n _ => rawNonneg n)))

theorem fullEquivalence : RawTarget ↔ CodedTarget := ⟨rawToCoded,codedToRaw⟩
end Peanlib.PrimeReciprocalDivergence
#print axioms Peanlib.PrimeReciprocalDivergence.rawToCoded
#print axioms Peanlib.PrimeReciprocalDivergence.codedToRaw
#print axioms Peanlib.PrimeReciprocalDivergence.fullEquivalence

