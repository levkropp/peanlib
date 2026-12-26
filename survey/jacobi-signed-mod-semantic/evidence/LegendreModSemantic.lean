import SignedModSemantic
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Peanlib.LegendreModSemantic
open Peanlib.ScopeListSum Peanlib.LegendreGateway Peanlib.LegendreSignedNative Peanlib.JacobiModNative Peanlib.SignedModSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def rawTarget : Prop := ∀ (p : Nat) [hp:Fact p.Prime] (a:Int), legendreSym p a=legendreSym p (a % (Int.ofNat p))
theorem closedSemanticEquivalence : rawTarget ↔ Peanlib.JacobiModNative.codedLegendreTarget := by
  constructor
  · intro raw p hp a b h
    letI : Fact p.Prime := ⟨hp.out⟩
    have er := (congIntIff p a b).mp h
    calc
      _ = legendreSym p a := semantic_character p a
      _ = legendreSym p (a % (Int.ofNat p)) := raw p a
      _ = legendreSym p (b % (Int.ofNat p)) := congrArg (legendreSym p) er
      _ = legendreSym p b := (raw p b).symm
      _ = _ := (semantic_character p b).symm
  · intro coded p hp a
    letI : Fact (factorPrime p) := ⟨hp.out⟩
    rw [←semantic_character p a,←semantic_character p (a % (Int.ofNat p))]
    exact @coded p ⟨hp.out⟩ a _ (congRem p a)
theorem rawToCoded : rawTarget → Peanlib.JacobiModNative.codedLegendreTarget := closedSemanticEquivalence.mp
theorem codedToRaw : Peanlib.JacobiModNative.codedLegendreTarget → rawTarget := closedSemanticEquivalence.mpr
theorem rawProof : rawTarget := codedToRaw Peanlib.JacobiModNative.codedLegendreProof
end Peanlib.LegendreModSemantic
#print axioms Peanlib.LegendreModSemantic.closedSemanticEquivalence
#print axioms Peanlib.LegendreModSemantic.rawToCoded
#print axioms Peanlib.LegendreModSemantic.codedToRaw
#print axioms Peanlib.LegendreModSemantic.rawProof
