import GraphSupport
import Arithmetic
import NNRatCoreSupport
import Mathlib.Data.Rat.Lemmas
namespace Peanlib.NNRatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem exact_325d3a24f3c1 : type_of% @Rat.pnatDen_eq_iff_den_eq := by
  intro q n
  have certificate := Replay.arithmetic q.den n.val
  exact Iff.intro (fun h => certificate.mp (congrArg Subtype.val h)) (fun h => Subtype.ext (certificate.mpr h))
end Peanlib.NNRatStructural
#print axioms Peanlib.NNRatStructural.exact_325d3a24f3c1
