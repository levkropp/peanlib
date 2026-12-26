import BertrandSupportReplay
import BertrandSupportBase
import Mathlib.NumberTheory.Bertrand
namespace Peanlib.BertrandSupportExact
open Peanlib.LegendreExact Peanlib.KummerExact Peanlib.FactorizationRangeGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem supportLaw : SupportLaw := BertrandSupportReplay.exportedNegative
theorem centralBinom_factorization_small (n:Nat) (hn:2<n) (no : ∀ p:Nat, cleanPrime p → n<p → 2*n<p) :
    chooseNat (2*n) n = fullRangeProd (chooseNat (2*n) n) (2*n/3+1) := smallGraph supportLaw n hn no
end Peanlib.BertrandSupportExact
#print axioms Peanlib.BertrandSupportExact.supportLaw
#print axioms Peanlib.BertrandSupportExact.centralBinom_factorization_small
