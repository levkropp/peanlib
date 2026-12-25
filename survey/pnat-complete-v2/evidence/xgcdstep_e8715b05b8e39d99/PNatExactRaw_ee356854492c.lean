import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ee356854492c : type_of% @PNat.XgcdType.finish_v := by
  intro u h
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp u.ap u.bp u.q u.r u.qp (Peanlib.SubgraphSupport.splitNat (Nat.succ_pos u.bp) (u.ap+1)) h (Peanlib.SubgraphSupport.subGraph u.q 1)
  exact Prod.ext certificate.1 certificate.2
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_ee356854492c
