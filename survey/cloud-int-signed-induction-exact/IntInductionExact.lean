/- Source-only draft; not yet accepted by stock Lean, NO COVERAGE CREDIT.
   Complete motives preserved. Arithmetic addresses are supplied by prior verified
   PA signed gap and adjacent/shift roots, not by the original induction theorems. -/
import Arithmetic
import GapHost
import Mathlib.Data.Int.Basic
namespace Peanlib.IntInductionExact
open Peanlib.IntOrderElim
open Peanlib.CheckedQuad.Difference (value)
private abbrev A := Replay.arithmetic
private theorem succValue (a b : Nat) : value (a+1) b = value a b + 1 := by
  have e := Peanlib.CheckedQuad.Difference.add a b 1 0
  rw [Nat.add_zero, Peanlib.CheckedQuad.Difference.pos] at e
  exact e
private theorem vlt (a b c d : Nat) : value a b < value c d ↔ a+d < b+c := by
  change value a b + 1 ≤ value c d ↔ _
  rw [←succValue, Peanlib.CheckedQuad.Difference.le]
  constructor
  · exact A.2.2.2.2.2.2.2.2.2.1 a b c d
  · exact A.2.2.2.2.2.2.2.2.1 a b c d
private theorem signedSucc (z : Int) : z < z+1 := by
  let p := reprPair z
  have e : value p.1 p.2 = z := reprEq z
  have w := (vlt p.1 p.2 (p.1+1) p.2).mpr (by rw [Nat.add_comm p.2 (p.1+1)]; exact A.2.2.2.2.2.2.2.2.2.2.1 p.1 p.2)
  rw [succValue, e] at w
  exact w
private theorem negAddress (z : Int) : z ≤ 0 → 0 ≤ -z := by
  intro h
  let p := reprPair z
  have e : value p.1 p.2 = z := reprEq z
  have hz : value p.1 p.2 ≤ value 0 0 := by rw [e]; exact h
  have hn := (Peanlib.CheckedQuad.Difference.le _ _ _ _).mp hz
  have hflip := A.2.2.2.2.1 p.1 p.2 0 0 hn
  have w := (Peanlib.CheckedQuad.Difference.le 0 0 p.2 p.1).mpr hflip
  rw [Peanlib.CheckedQuad.Difference.flip p.1 p.2, e] at w
  exact w
private theorem gap (a b : Int) (h : a ≤ b) : ∃ n : Nat, a + (n : Int) = b := by
  have hw := gapLE (reprPair a).1 (reprPair a).2 (reprPair b).1 (reprPair b).2
    (by rw [reprEq, reprEq]; exact h)
  rw [reprEq,reprEq] at hw
  exact hw
private theorem gapStrict (a b : Int) (h : a < b) : ∃ n : Nat, a + (n.succ : Int) = b := by
  have hw := gapLT (reprPair a).1 (reprPair a).2 (reprPair b).1 (reprPair b).2
    (by rw [reprEq,reprEq]; exact h)
  rw [reprEq,reprEq] at hw
  exact hw

private theorem zeroAddCF (z:Int) : 0+z=z := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => rfl
private theorem negSuccAddr (n:Nat) : -(Int.ofNat n.succ) = -(Int.ofNat n)-1 := by cases n <;> rfl
private theorem zeroOrder (i:Int) : 0≤i ∨ i≤0 := by
  let p := reprPair i
  have h : value p.1 p.2=i := reprEq i
  cases Nat.le_total p.2 p.1 with
  | inl hi =>
    have w := (Peanlib.CheckedQuad.Difference.le 0 0 p.1 p.2).mpr (by rw [Nat.zero_add,Nat.zero_add]; exact hi)
    rw [h] at w
    exact Or.inl w
  | inr hi =>
    have w := (Peanlib.CheckedQuad.Difference.le p.1 p.2 0 0).mpr (by rw [Nat.add_zero,Nat.add_zero]; exact hi)
    rw [h] at w
    exact Or.inr w

theorem inductionOnCF {motive : Int → Prop} (i : Int)
    (zero : motive 0) (succ : ∀ i:Nat, motive i → motive (i+1))
    (pred : ∀ i:Nat, motive (-i) → motive (-i-1)) : motive i := by
  cases zeroOrder i with
  | inl hi =>
    obtain ⟨n,hn⟩ := gap 0 i hi
    have e : (n:Int)=i := (zeroAddCF _).symm.trans hn
    rw [←e]
    clear hn e hi
    induction n with | zero => exact zero | succ n ih => exact succ n ih
  | inr hi =>
    obtain ⟨n,hn⟩ := gap 0 (-i) (negAddress i hi)
    have e0 : (n:Int) = -i := (zeroAddCF _).symm.trans hn
    have e : -(n:Int) = i := (congrArg Neg.neg e0).trans (Int.neg_neg i)
    rw [←e]
    clear hn e e0 hi
    induction n with
    | zero => exact zero
    | succ n ih => exact (negSuccAddr n).symm ▸ pred n ih


end Peanlib.IntInductionExact
#print axioms Peanlib.IntInductionExact.inductionOnCF
