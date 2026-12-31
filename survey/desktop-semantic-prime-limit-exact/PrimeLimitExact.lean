import PrimeLimitSemantic
import PrimeLimitSurjReplay
import PrimeLimitFacReplay
import PrimeLimitCore
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.PrimeLimit
open Peanlib.Compare Peanlib.SemanticUpgrade.PrimeLimitCore

theorem supportingFactorial : FactorialTotal := PrimeLimitFacReplay.exportedNegative

theorem supportingSurjection : PrimeCountSurjLaws := PrimeLimitSurjReplay.exportedNegative

theorem exactBelow : cleanTendsto Peanlib.PrimeCountingView.countBelow :=
  positiveThresholdTendsto _ (positiveBelowFrom Peanlib.PrimeLimitSemantic.total supportingFactorial supportingSurjection)

theorem exactInclusive : cleanTendsto Peanlib.PrimeCountingView.countLE :=
  positiveThresholdTendsto _ (positiveInclusiveFrom Peanlib.PrimeLimitSemantic.total supportingFactorial supportingSurjection)

#print axioms Peanlib.PrimeLimitSemantic.total
#print axioms supportingFactorial
#print axioms supportingSurjection
#print axioms exactBelow
#print axioms exactInclusive
end Peanlib.SemanticUpgrade.PrimeLimit