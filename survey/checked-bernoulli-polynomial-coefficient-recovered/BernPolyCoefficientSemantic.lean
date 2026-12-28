import CoefficientCodedDraft
import BernPolyCoefficientFormal
namespace Peanlib.BernPolyCoefficientSemantic
open Peanlib.BernPolyRecovered Peanlib.BernPolyCoeffRecovered
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem completeArithmetic : Complete := Peanlib.BernPolyCoefficientFormal.exportedNegative
theorem codedProof : codedCoeffTarget := exactFromPA completeArithmetic
theorem equivalence : rawCoeffTarget ↔ codedCoeffTarget := coeffEquiv
theorem rawToCoded : rawCoeffTarget → codedCoeffTarget := equivalence.mp
theorem codedToRaw : codedCoeffTarget → rawCoeffTarget := equivalence.mpr
theorem semantic : rawCoeffTarget := codedToRaw codedProof
end Peanlib.BernPolyCoefficientSemantic
#print axioms Peanlib.BernPolyCoefficientSemantic.completeArithmetic
#print axioms Peanlib.BernPolyCoefficientSemantic.codedProof
#print axioms Peanlib.BernPolyCoefficientSemantic.equivalence
#print axioms Peanlib.BernPolyCoefficientSemantic.rawToCoded
#print axioms Peanlib.BernPolyCoefficientSemantic.codedToRaw
