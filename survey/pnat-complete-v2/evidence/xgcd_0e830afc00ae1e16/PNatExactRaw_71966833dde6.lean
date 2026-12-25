import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_71966833dde6 : type_of% @PNat.XgcdType.rq_eq := by
  intro u
  have certificate := Replay.arithmetic u.ap u.bp u.q u.r (Peanlib.SubgraphSupport.divGraph (u.ap+1) (u.bp+1)) (Peanlib.SubgraphSupport.modGraph (u.ap+1) (u.bp+1))
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_71966833dde6
