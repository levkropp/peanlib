import JacobiDenomNative
import JacobiSignedSemantic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace Peanlib.JacobiDenomSemantic
open Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative Peanlib.JacobiDenomNative Peanlib.JacobiSignedSemantic
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def rawTarget : Prop := ∀ (a:Int) (u v:Nat), u≠0→v≠0→jacobiSym a (u*v)=jacobiSym a u * jacobiSym a v
def rawInstTarget : Prop := ∀ (a:Int) (u v:Nat) [NeZero u] [NeZero v], jacobiSym a (u*v)=jacobiSym a u * jacobiSym a v

theorem explicitEquivalence : rawTarget ↔ Peanlib.JacobiDenomNative.codedTarget := by
  constructor
  · intro raw a u v hu hv
    rw [rawJacobiCode a (u*v),rawJacobiCode a u,rawJacobiCode a v]
    exact raw a u v hu hv
  · intro coded a u v hu hv
    rw [←rawJacobiCode a (u*v),←rawJacobiCode a u,←rawJacobiCode a v]
    exact coded a u v hu hv

theorem instEquivalence : rawInstTarget ↔ Peanlib.JacobiDenomNative.codedTarget := by
  constructor
  · intro raw a u v hu hv
    letI : NeZero u := ⟨hu⟩
    letI : NeZero v := ⟨hv⟩
    rw [rawJacobiCode a (u*v),rawJacobiCode a u,rawJacobiCode a v]
    exact raw a u v
  · intro coded a u v hu hv
    rw [←rawJacobiCode a (u*v),←rawJacobiCode a u,←rawJacobiCode a v]
    exact coded a u v hu.out hv.out
theorem explicitRawToCoded : rawTarget → Peanlib.JacobiDenomNative.codedTarget := explicitEquivalence.mp
theorem explicitCodedToRaw : Peanlib.JacobiDenomNative.codedTarget → rawTarget := explicitEquivalence.mpr
theorem explicitRawProof : rawTarget := explicitCodedToRaw Peanlib.JacobiDenomNative.codedProof
theorem instRawToCoded : rawInstTarget → Peanlib.JacobiDenomNative.codedTarget := instEquivalence.mp
theorem instCodedToRaw : Peanlib.JacobiDenomNative.codedTarget → rawInstTarget := instEquivalence.mpr
theorem instRawProof : rawInstTarget := instCodedToRaw Peanlib.JacobiDenomNative.codedProof
end Peanlib.JacobiDenomSemantic
#print axioms Peanlib.JacobiDenomSemantic.explicitEquivalence
#print axioms Peanlib.JacobiDenomSemantic.instEquivalence
#print axioms Peanlib.JacobiDenomSemantic.explicitRawToCoded
#print axioms Peanlib.JacobiDenomSemantic.explicitCodedToRaw
#print axioms Peanlib.JacobiDenomSemantic.explicitRawProof
#print axioms Peanlib.JacobiDenomSemantic.instRawToCoded
#print axioms Peanlib.JacobiDenomSemantic.instCodedToRaw
#print axioms Peanlib.JacobiDenomSemantic.instRawProof
