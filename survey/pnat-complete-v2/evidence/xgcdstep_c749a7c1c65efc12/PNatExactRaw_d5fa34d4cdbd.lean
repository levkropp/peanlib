import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d5fa34d4cdbd : type_of% @PNat.XgcdType.step_v := by
  intro u h
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp u.ap u.bp u.q u.r (u.r-1) (Peanlib.SubgraphSupport.splitNat (Nat.succ_pos u.bp) (u.ap+1)) h (Peanlib.SubgraphSupport.subGraph u.r 1)
  exact Prod.ext certificate.1 certificate.2
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_d5fa34d4cdbd
