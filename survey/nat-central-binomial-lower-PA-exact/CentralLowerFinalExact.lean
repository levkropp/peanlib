import CentralLowerReplay
import CentralLowerGraphBase
import Mathlib.Data.Nat.Choose.Central
namespace Peanlib.CentralLowerGraphExact
open Peanlib.KummerExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem fullCentralLowerLaw : CentralLowerLaw := CentralLowerReplay.exportedNegative
theorem four_pow_lt_mul_centralBinom (n:Nat) (h:4≤n):
    Nat.pow 4 n<n*chooseNat (2*n) n := centralStrictGraph fullCentralLowerLaw n h
theorem four_pow_le_two_mul_self_mul_centralBinom (n:Nat) (h:0<n):
    Nat.pow 4 n≤2*n*chooseNat (2*n) n := centralWeakGraph fullCentralLowerLaw n h
end Peanlib.CentralLowerGraphExact
#print axioms Peanlib.CentralLowerGraphExact.fullCentralLowerLaw
#print axioms Peanlib.CentralLowerGraphExact.four_pow_lt_mul_centralBinom
#print axioms Peanlib.CentralLowerGraphExact.four_pow_le_two_mul_self_mul_centralBinom
