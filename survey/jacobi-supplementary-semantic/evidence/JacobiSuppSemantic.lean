import ChiSuppSemantic
import JacobiSignedSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Peanlib.JacobiSuppSemantic
open Peanlib.ScopeListSum Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.JacobiSignedNative Peanlib.JacobiSignedSemantic Peanlib.JacobiSuppNative Peanlib.ChiSuppSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000

def negOneRawTarget : Prop := ∀ (n:Nat), Odd n→jacobiSym (-1) n=ZMod.χ₄ n
theorem negOneEquivalence : negOneRawTarget ↔ Peanlib.JacobiSuppNative.negOneJacobiTarget := by
  constructor
  · intro raw n hn
    have odd:n%2=1 := Nat.odd_iff.mp ((oddNEquiv n).mpr hn)
    exact (rawJacobiCode (-1) n).trans ((raw n ((oddNEquiv n).mpr hn)).trans (chi4Decode n odd).symm)
  · intro coded n hn
    exact (rawJacobiCode (-1) n).symm.trans ((coded n ((oddNEquiv n).mp hn)).trans (chi4Decode n (Nat.odd_iff.mp hn)))
theorem negOneRawToCoded : negOneRawTarget → Peanlib.JacobiSuppNative.negOneJacobiTarget := negOneEquivalence.mp
theorem negOneCodedToRaw : Peanlib.JacobiSuppNative.negOneJacobiTarget → negOneRawTarget := negOneEquivalence.mpr
theorem negOneRawProof : negOneRawTarget := negOneCodedToRaw Peanlib.JacobiSuppNative.negOneJacobiProof

def twoRawTarget : Prop := ∀ (n:Nat), Odd n→jacobiSym 2 n=ZMod.χ₈ n
theorem twoEquivalence : twoRawTarget ↔ Peanlib.JacobiSuppNative.twoJacobiTarget := by
  constructor
  · intro raw n hn
    have odd:n%2=1 := Nat.odd_iff.mp ((oddNEquiv n).mpr hn)
    exact (rawJacobiCode 2 n).trans ((raw n ((oddNEquiv n).mpr hn)).trans (chi8Decode n odd).symm)
  · intro coded n hn
    exact (rawJacobiCode 2 n).symm.trans ((coded n ((oddNEquiv n).mp hn)).trans (chi8Decode n (Nat.odd_iff.mp hn)))
theorem twoRawToCoded : twoRawTarget → Peanlib.JacobiSuppNative.twoJacobiTarget := twoEquivalence.mp
theorem twoCodedToRaw : Peanlib.JacobiSuppNative.twoJacobiTarget → twoRawTarget := twoEquivalence.mpr
theorem twoRawProof : twoRawTarget := twoCodedToRaw Peanlib.JacobiSuppNative.twoJacobiProof

def negTwoRawTarget : Prop := ∀ (n:Nat), Odd n→jacobiSym (-2) n=ZMod.χ₈' n
theorem negTwoEquivalence : negTwoRawTarget ↔ Peanlib.JacobiSuppNative.negTwoJacobiTarget := by
  constructor
  · intro raw n hn
    have odd:n%2=1 := Nat.odd_iff.mp ((oddNEquiv n).mpr hn)
    exact (rawJacobiCode (-2) n).trans ((raw n ((oddNEquiv n).mpr hn)).trans (chi8NegDecode n odd).symm)
  · intro coded n hn
    exact (rawJacobiCode (-2) n).symm.trans ((coded n ((oddNEquiv n).mp hn)).trans (chi8NegDecode n (Nat.odd_iff.mp hn)))
theorem negTwoRawToCoded : negTwoRawTarget → Peanlib.JacobiSuppNative.negTwoJacobiTarget := negTwoEquivalence.mp
theorem negTwoCodedToRaw : Peanlib.JacobiSuppNative.negTwoJacobiTarget → negTwoRawTarget := negTwoEquivalence.mpr
theorem negTwoRawProof : negTwoRawTarget := negTwoCodedToRaw Peanlib.JacobiSuppNative.negTwoJacobiProof
end Peanlib.JacobiSuppSemantic
#print axioms Peanlib.JacobiSuppSemantic.negOneEquivalence
#print axioms Peanlib.JacobiSuppSemantic.negOneRawToCoded
#print axioms Peanlib.JacobiSuppSemantic.negOneCodedToRaw
#print axioms Peanlib.JacobiSuppSemantic.negOneRawProof
#print axioms Peanlib.JacobiSuppSemantic.twoEquivalence
#print axioms Peanlib.JacobiSuppSemantic.twoRawToCoded
#print axioms Peanlib.JacobiSuppSemantic.twoCodedToRaw
#print axioms Peanlib.JacobiSuppSemantic.twoRawProof
#print axioms Peanlib.JacobiSuppSemantic.negTwoEquivalence
#print axioms Peanlib.JacobiSuppSemantic.negTwoRawToCoded
#print axioms Peanlib.JacobiSuppSemantic.negTwoCodedToRaw
#print axioms Peanlib.JacobiSuppSemantic.negTwoRawProof
