import SignedPairSemantics
namespace Peanlib.ScopeListSum

def RawSignedPair : Prop := ∀ {xy : Int×Int} {z : Int}, xy∈Int.divisorsAntidiag z ↔ xy.1*xy.2=z ∧ z≠0

theorem rawToCodedPair : RawSignedPair → signedTarget := by
  intro h xy z
  exact (signedPairRawBridge z xy).symm.trans h

theorem codedToRawPair : signedTarget → RawSignedPair := by
  intro h xy z
  exact (signedPairRawBridge z xy).trans h

theorem wholeSignedPairEquivalence : RawSignedPair ↔ signedTarget := ⟨rawToCodedPair,codedToRawPair⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.rawToCodedPair
#print axioms Peanlib.ScopeListSum.codedToRawPair
#print axioms Peanlib.ScopeListSum.wholeSignedPairEquivalence
#print axioms Peanlib.ScopeListSum.codedPairTarget
