import ChiSuppSemantic
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Peanlib.LegendreSuppSemantic
open Peanlib.ScopeListSum Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.JacobiSuppNative Peanlib.ChiSuppSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false

def negOneRawTarget : Prop := ∀ (p:Nat) [Fact p.Prime], p≠2→legendreSym p (-1)=ZMod.χ₄ p
theorem negOneEquivalence : negOneRawTarget ↔ Peanlib.JacobiSuppNative.negOnePrimeTarget := by
  constructor
  · intro raw p hp h2
    letI : Fact p.Prime := ⟨hp.out⟩
    have odd: p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    exact (semantic_character p (-1)).trans ((raw p h2).trans (chi4Decode p odd).symm)
  · intro coded p hp h2
    letI : Fact (factorPrime p) := ⟨hp.out⟩
    have odd:p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    exact (semantic_character p (-1)).symm.trans ((@coded p ⟨hp.out⟩ h2).trans (chi4Decode p odd))
theorem negOneRawToCoded : negOneRawTarget → Peanlib.JacobiSuppNative.negOnePrimeTarget := negOneEquivalence.mp
theorem negOneCodedToRaw : Peanlib.JacobiSuppNative.negOnePrimeTarget → negOneRawTarget := negOneEquivalence.mpr
theorem negOneRawProof : negOneRawTarget := negOneCodedToRaw Peanlib.JacobiSuppNative.negOnePrimeProof

def twoRawTarget : Prop := ∀ (p:Nat) [Fact p.Prime], p≠2→legendreSym p 2=ZMod.χ₈ p
theorem twoEquivalence : twoRawTarget ↔ Peanlib.JacobiSuppNative.twoPrimeTarget := by
  constructor
  · intro raw p hp h2
    letI : Fact p.Prime := ⟨hp.out⟩
    have odd: p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    exact (semantic_character p 2).trans ((raw p h2).trans (chi8Decode p odd).symm)
  · intro coded p hp h2
    letI : Fact (factorPrime p) := ⟨hp.out⟩
    have odd:p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    exact (semantic_character p 2).symm.trans ((@coded p ⟨hp.out⟩ h2).trans (chi8Decode p odd))
theorem twoRawToCoded : twoRawTarget → Peanlib.JacobiSuppNative.twoPrimeTarget := twoEquivalence.mp
theorem twoCodedToRaw : Peanlib.JacobiSuppNative.twoPrimeTarget → twoRawTarget := twoEquivalence.mpr
theorem twoRawProof : twoRawTarget := twoCodedToRaw Peanlib.JacobiSuppNative.twoPrimeProof

def negTwoRawTarget : Prop := ∀ (p:Nat) [Fact p.Prime], p≠2→legendreSym p (-2)=ZMod.χ₈' p
theorem negTwoEquivalence : negTwoRawTarget ↔ Peanlib.JacobiSuppNative.negTwoPrimeTarget := by
  constructor
  · intro raw p hp h2
    letI : Fact p.Prime := ⟨hp.out⟩
    have odd: p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    exact (semantic_character p (-2)).trans ((raw p h2).trans (chi8NegDecode p odd).symm)
  · intro coded p hp h2
    letI : Fact (factorPrime p) := ⟨hp.out⟩
    have odd:p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    exact (semantic_character p (-2)).symm.trans ((@coded p ⟨hp.out⟩ h2).trans (chi8NegDecode p odd))
theorem negTwoRawToCoded : negTwoRawTarget → Peanlib.JacobiSuppNative.negTwoPrimeTarget := negTwoEquivalence.mp
theorem negTwoCodedToRaw : Peanlib.JacobiSuppNative.negTwoPrimeTarget → negTwoRawTarget := negTwoEquivalence.mpr
theorem negTwoRawProof : negTwoRawTarget := negTwoCodedToRaw Peanlib.JacobiSuppNative.negTwoPrimeProof
end Peanlib.LegendreSuppSemantic
#print axioms Peanlib.LegendreSuppSemantic.negOneEquivalence
#print axioms Peanlib.LegendreSuppSemantic.negOneRawToCoded
#print axioms Peanlib.LegendreSuppSemantic.negOneCodedToRaw
#print axioms Peanlib.LegendreSuppSemantic.negOneRawProof
#print axioms Peanlib.LegendreSuppSemantic.twoEquivalence
#print axioms Peanlib.LegendreSuppSemantic.twoRawToCoded
#print axioms Peanlib.LegendreSuppSemantic.twoCodedToRaw
#print axioms Peanlib.LegendreSuppSemantic.twoRawProof
#print axioms Peanlib.LegendreSuppSemantic.negTwoEquivalence
#print axioms Peanlib.LegendreSuppSemantic.negTwoRawToCoded
#print axioms Peanlib.LegendreSuppSemantic.negTwoCodedToRaw
#print axioms Peanlib.LegendreSuppSemantic.negTwoRawProof
