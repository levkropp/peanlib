import Replay
import FinsetCardSemantic
namespace Peanlib.FinsetCardSemantic
theorem codedTarget : CodedCard := Peanlib.FinTable.injectionLaw Replay.exportedNegative
theorem closedSemanticEquivalence : RawCard.{u} ↔ CodedCard := semanticEquivalence (Peanlib.FinTable.appendLaw Replay.exportedNegative)
end Peanlib.FinsetCardSemantic
#print axioms Peanlib.FinsetCardSemantic.codedTarget
#print axioms Peanlib.FinsetCardSemantic.closedSemanticEquivalence
