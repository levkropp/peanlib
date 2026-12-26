import JacobiZeroGcd
import JacobiSignedSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Peanlib.JacobiZeroSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative Peanlib.JacobiZeroNative Peanlib.JacobiZeroGcd Peanlib.JacobiSignedSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def rawTarget : Prop := ∀ (a:Int) (b:Nat), jacobiSym a b=0 ↔ b≠0 ∧ a.gcd (Int.ofNat b)≠1
theorem closedSemanticEquivalence : rawTarget ↔ Peanlib.JacobiZeroNative.codedTarget := by
  constructor
  · intro raw a b
    constructor
    · intro hz
      have h := (raw a b).mp ((rawJacobiCode a b).symm.trans hz)
      exact ⟨h.1,(commonIff a b).mpr h.2⟩
    · intro h
      exact (rawJacobiCode a b).trans ((raw a b).mpr ⟨h.1,(commonIff a b).mp h.2⟩)
  · intro coded a b
    constructor
    · intro hz
      have h := (coded a b).mp ((rawJacobiCode a b).trans hz)
      exact ⟨h.1,(commonIff a b).mp h.2⟩
    · intro h
      exact (rawJacobiCode a b).symm.trans ((coded a b).mpr ⟨h.1,(commonIff a b).mpr h.2⟩)
theorem rawToCoded : rawTarget → Peanlib.JacobiZeroNative.codedTarget := closedSemanticEquivalence.mp
theorem codedToRaw : Peanlib.JacobiZeroNative.codedTarget → rawTarget := closedSemanticEquivalence.mpr
theorem rawProof : rawTarget := codedToRaw Peanlib.JacobiZeroNative.codedProof
end Peanlib.JacobiZeroSemantic
#print axioms Peanlib.JacobiZeroSemantic.closedSemanticEquivalence
#print axioms Peanlib.JacobiZeroSemantic.rawToCoded
#print axioms Peanlib.JacobiZeroSemantic.codedToRaw
#print axioms Peanlib.JacobiZeroSemantic.rawProof
