import JacobiNegNative
import ChiSuppSemantic
import JacobiSignedSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Peanlib.JacobiNegSemantic
open Peanlib.ScopeListSum Peanlib.JacobiNative Peanlib.JacobiSignedNative Peanlib.JacobiSignedSemantic Peanlib.JacobiSuppNative Peanlib.JacobiNegNative Peanlib.ChiSuppSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def rawTarget : Prop := ∀ (a:Int) (n:Nat), Odd n→jacobiSym (-a) n=ZMod.χ₄ n*jacobiSym a n
theorem closedSemanticEquivalence : rawTarget ↔ Peanlib.JacobiNegNative.jacobiTarget := by
  constructor
  · intro raw a n hn
    have odd:Odd n := (oddNEquiv n).mpr hn
    rw [rawJacobiCode (Int.neg a) n,chi4Decode n (Nat.odd_iff.mp odd),rawJacobiCode a n]
    exact raw a n odd
  · intro coded a n hn
    rw [←rawJacobiCode (-a) n,←chi4Decode n (Nat.odd_iff.mp hn),←rawJacobiCode a n]
    exact coded a n ((oddNEquiv n).mp hn)
theorem rawToCoded : rawTarget → Peanlib.JacobiNegNative.jacobiTarget := closedSemanticEquivalence.mp
theorem codedToRaw : Peanlib.JacobiNegNative.jacobiTarget → rawTarget := closedSemanticEquivalence.mpr
theorem rawProof : rawTarget := codedToRaw Peanlib.JacobiNegNative.jacobiProof
end Peanlib.JacobiNegSemantic
#print axioms Peanlib.JacobiNegSemantic.closedSemanticEquivalence
#print axioms Peanlib.JacobiNegSemantic.rawToCoded
#print axioms Peanlib.JacobiNegSemantic.codedToRaw
#print axioms Peanlib.JacobiNegSemantic.rawProof
