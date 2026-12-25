import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_238a8d9d31e2 : type_of% @PNat.XgcdType.v_eq_succ_vp := by
  intro u
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp u.ap u.bp
  exact Prod.ext certificate.1 certificate.2
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_238a8d9d31e2
