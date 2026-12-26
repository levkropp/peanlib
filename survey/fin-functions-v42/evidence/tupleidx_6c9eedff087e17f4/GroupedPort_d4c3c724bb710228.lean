import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import FinTupleIndex
import ListNodupCount
import ListOffDiagIndex
import ListZipSnd
import Mathlib.Data.List.Sigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d4c3c724bb71 : type_of% @List.nodup_zipIdx_map_snd := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListZipSnd.zipSndNodup certificate l 0
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d4c3c724bb71
