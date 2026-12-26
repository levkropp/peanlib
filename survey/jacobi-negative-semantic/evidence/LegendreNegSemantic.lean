import JacobiNegNative
import ChiSuppSemantic
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Peanlib.LegendreNegSemantic
open Peanlib.ScopeListSum Peanlib.LegendreGateway Peanlib.JacobiSuppNative Peanlib.JacobiNegNative Peanlib.ChiSuppSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
def rawTarget : Prop := ∀ (p:Nat) [Fact p.Prime], p≠2→∀ a:Int, legendreSym p (-a)=ZMod.χ₄ p*legendreSym p a
theorem closedSemanticEquivalence : rawTarget ↔ Peanlib.JacobiNegNative.primeTarget := by
  constructor
  · intro raw p hp h2 a
    letI : Fact p.Prime := ⟨hp.out⟩
    have odd:p%2=1 := Nat.odd_iff.mp ((show Nat.Prime p from hp.out).odd_of_ne_two h2)
    rw [semantic_character p (Int.neg a),chi4Decode p odd,semantic_character p a]
    exact raw p h2 a
  · intro coded p hp h2 a
    letI : Fact (factorPrime p) := ⟨hp.out⟩
    have odd:p%2=1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2)
    rw [←semantic_character p (-a),←chi4Decode p odd,←semantic_character p a]
    exact @coded p ⟨hp.out⟩ h2 a
theorem rawToCoded : rawTarget → Peanlib.JacobiNegNative.primeTarget := closedSemanticEquivalence.mp
theorem codedToRaw : Peanlib.JacobiNegNative.primeTarget → rawTarget := closedSemanticEquivalence.mpr
theorem rawProof : rawTarget := codedToRaw Peanlib.JacobiNegNative.primeProof
end Peanlib.LegendreNegSemantic
#print axioms Peanlib.LegendreNegSemantic.closedSemanticEquivalence
#print axioms Peanlib.LegendreNegSemantic.rawToCoded
#print axioms Peanlib.LegendreNegSemantic.codedToRaw
#print axioms Peanlib.LegendreNegSemantic.rawProof
