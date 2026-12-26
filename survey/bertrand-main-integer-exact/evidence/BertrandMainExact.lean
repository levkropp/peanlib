import BertrandIntegerFormal
import BertrandMainBase
import Mathlib.NumberTheory.Bertrand
namespace Peanlib.BertrandMainExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem fullMainLaw : MainLaw := BertrandIntegerFormal.exportedNegative
theorem bertrand_main_inequality {n : Nat} (h : 512≤n) :
    n * Nat.pow (2*n) (Nat.sqrt (2*n)) * Nat.pow 4 (2*n/3) ≤ Nat.pow 4 n := mainGraph fullMainLaw h
end Peanlib.BertrandMainExact
#print axioms Peanlib.BertrandMainExact.fullMainLaw
#print axioms Peanlib.BertrandMainExact.bertrand_main_inequality
