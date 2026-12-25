import GraphBridge
import Mathlib.Data.Nat.Digits.Lemmas

namespace Peanlib.FixedLengthCardSemantic
open Peanlib.Compare
open scoped BigOperators

abbrev RawCard : Prop := ∀ {b : Nat} (hb : 1<b) (l : Nat), (List.fixedLengthDigits hb l).card=Nat.pow b l

-- Same first-order beta-trace formula used for two interpretations:
-- the cardinal count recurrence and the ordinary radix power recurrence.
abbrev CodedCard : Prop := ∀ b l p q : Nat, nle 2 b →
  nTrace (fun _ x=>x*b) l p → nTrace (fun _ x=>x*b) l q → p=q

abbrev TotalPower : Prop := ∀ b l, nEx (nTrace (fun _ x=>x*b) l)

theorem rawCardZero {b : Nat} (hb : 1<b) : (List.fixedLengthDigits hb 0).card=1 := by
  rw [List.fixedLengthDigits_zero]
  exact Finset.card_singleton _

-- Only the one-step disjoint-union recurrence is used, never the closed
-- cardinal formula being translated.
theorem rawCardStep {b : Nat} (hb : 1<b) (l : Nat) :
    (List.fixedLengthDigits hb (l+1)).card=(List.fixedLengthDigits hb l).card*b := by
  classical
  rw [List.fixedLengthDigits_succ_eq_disjiUnion,Finset.card_disjiUnion]
  calc
    _ = ∑ d ∈ Finset.range b, (List.fixedLengthDigits hb l).card := by
      apply Finset.sum_congr rfl
      intro d hd
      unfold List.consFixedLengthDigits
      exact Finset.card_image_of_injective _ (fun x y h=> (List.cons.inj h).2)
    _ = _ := by simp [Nat.mul_comm]

theorem rawToCoded (raw : RawCard) : CodedCard := by
  intro b l p q hb hp hq
  have H : 1<b := (nleIff _ _).mp hb
  have ep : p=(List.fixedLengthDigits H l).card :=
    readTrace (f := fun i=>(List.fixedLengthDigits H i).card) (rawCardZero H) (rawCardStep H) hp
  have eq : q=Nat.pow b l := readTrace (f := fun i=>Nat.pow b i) rfl (fun _=>rfl) hq
  exact ep.trans ((raw H l).trans eq.symm)

theorem codedToRaw (total : TotalPower) (coded : CodedCard) : RawCard := by
  intro b hb l
  let c := (List.fixedLengthDigits hb l).card
  have hc : nTrace (fun _ x=>x*b) l c :=
    (traceIff (f := fun i=>(List.fixedLengthDigits hb i).card) (rawCardZero hb) (rawCardStep hb) l c (total b l)).mpr rfl
  have hp := (nPowerIff total b l (Nat.pow b l)).mpr rfl
  exact coded b l c (Nat.pow b l) ((nleIff _ _).mpr hb) hc hp

theorem powerTotal : TotalPower := by
  intro b l deny
  apply Replay.exportedNegative
  intro total unique
  exact total b l deny

theorem codedTarget : CodedCard := by
  intro b l p q hb hp hq
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro total unique
  exact deny (unique b l p q hb hp hq)

theorem closedSemanticEquivalence : RawCard ↔ CodedCard :=
  ⟨rawToCoded,codedToRaw powerTotal⟩

end Peanlib.FixedLengthCardSemantic

#print axioms Peanlib.FixedLengthCardSemantic.rawCardZero
#print axioms Peanlib.FixedLengthCardSemantic.rawCardStep
#print axioms Peanlib.FixedLengthCardSemantic.powerTotal
#print axioms Peanlib.FixedLengthCardSemantic.rawToCoded
#print axioms Peanlib.FixedLengthCardSemantic.codedToRaw
#print axioms Peanlib.FixedLengthCardSemantic.codedTarget
#print axioms Peanlib.FixedLengthCardSemantic.closedSemanticEquivalence
