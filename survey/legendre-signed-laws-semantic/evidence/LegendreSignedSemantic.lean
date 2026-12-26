import LegendreSignedNative
namespace Peanlib.LegendreSignedSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.LegendreGateway Peanlib.LegendreSignedNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def rawMulTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a b:Int),
    @legendreSym p ⟨hp.out⟩ (a*b)=@legendreSym p ⟨hp.out⟩ a * @legendreSym p ⟨hp.out⟩ b
theorem mulEquivalence : rawMulTarget ↔ codedMulTarget := by
  constructor
  · intro h p hp a b
    change cleanLegendre p hp.out (a*b) = cleanLegendre p hp.out a * cleanLegendre p hp.out b
    rw [semantic_character p (a*b),semantic_character p a,semantic_character p b]
    exact @h p hp a b
  · intro h p hp a b
    rw [←semantic_character p (a*b),←semantic_character p a,←semantic_character p b]
    exact @h p hp a b
theorem mulRawToCoded : rawMulTarget → codedMulTarget := mulEquivalence.mp
theorem mulCodedToRaw : codedMulTarget → rawMulTarget := mulEquivalence.mpr
theorem mulRawProof : rawMulTarget := mulCodedToRaw codedMulProof

def rawZeroTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a:Int),
    @legendreSym p ⟨hp.out⟩ a=0 ↔ (a:ZMod p)=0
theorem zeroEquivalence : rawZeroTarget ↔ codedZeroTarget := by
  constructor
  · intro h p hp a
    rw [semantic_character p a]
    exact @h p hp a
  · intro h p hp a
    rw [←semantic_character p a]
    exact @h p hp a
theorem zeroRawToCoded : rawZeroTarget → codedZeroTarget := zeroEquivalence.mp
theorem zeroCodedToRaw : codedZeroTarget → rawZeroTarget := zeroEquivalence.mpr
theorem zeroRawProof : rawZeroTarget := zeroCodedToRaw codedZeroProof
end Peanlib.LegendreSignedSemantic
#print axioms Peanlib.LegendreSignedSemantic.mulEquivalence
#print axioms Peanlib.LegendreSignedSemantic.mulRawToCoded
#print axioms Peanlib.LegendreSignedSemantic.mulCodedToRaw
#print axioms Peanlib.LegendreSignedSemantic.mulRawProof
#print axioms Peanlib.LegendreSignedSemantic.zeroEquivalence
#print axioms Peanlib.LegendreSignedSemantic.zeroRawToCoded
#print axioms Peanlib.LegendreSignedSemantic.zeroCodedToRaw
#print axioms Peanlib.LegendreSignedSemantic.zeroRawProof
