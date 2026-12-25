import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f2fc8a5b5705 : type_of% @PNat.XgcdType.qp_eq := by
  intro u h
  have certificate := Replay.arithmetic u.ap u.bp u.q u.r u.qp (Peanlib.SubgraphSupport.splitNat (Nat.succ_pos u.bp) (u.ap+1)) h (Peanlib.SubgraphSupport.subGraph u.q 1)
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_f2fc8a5b5705
