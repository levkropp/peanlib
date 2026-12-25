import Replay
import FiniteFunctionSemantic
namespace Peanlib.FiniteFunctionSemantic
theorem codedTarget : CodedInject := injectLaw Replay.exportedNegative
theorem closedSemanticEquivalence : RawInject↔CodedInject := semanticEquivalence Replay.exportedNegative
end Peanlib.FiniteFunctionSemantic
#print axioms Peanlib.FiniteFunctionSemantic.codedTarget
#print axioms Peanlib.FiniteFunctionSemantic.closedSemanticEquivalence
