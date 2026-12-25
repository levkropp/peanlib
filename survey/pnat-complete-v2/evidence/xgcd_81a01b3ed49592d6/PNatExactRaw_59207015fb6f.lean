import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_59207015fb6f : type_of% @PNat.XgcdType.step_wf := by
  intro u h
  have certificate := Replay.arithmetic u.bp u.r (u.r-1) (Peanlib.SubgraphSupport.subGraph u.r 1) h (Nat.mod_lt (u.ap+1) (Nat.succ_pos u.bp))
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_59207015fb6f
