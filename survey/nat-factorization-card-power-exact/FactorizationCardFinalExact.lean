import FactorizationCardReplay
import FactorizationCardGraphBase
import Mathlib.Data.Nat.Factorization.Basic
namespace Peanlib.FactorizationCardGraphExact
open Peanlib.LegendreExact Peanlib.FactorialFactorizationExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem fullCardLaw : CardLaw := FactorizationCardReplay.exportedNegative

theorem factorization_eq_card_pow_dvd (n:Nat) {p:Nat} (hp:cleanPrime p) :
    scalarFactor n p=cleanCard p n (n-1) := cardN fullCardLaw p n hp

theorem factorization_eq_card_pow_dvd_of_lt {b m n:Nat} (hm:cleanPrime m) (hn:0<n) (hb:n<Nat.pow m b) :
    scalarFactor n m=cleanCard m n (b-1) := cardBound fullCardLaw m n b hm hn hb
end Peanlib.FactorizationCardGraphExact
#print axioms Peanlib.FactorizationCardGraphExact.fullCardLaw
#print axioms Peanlib.FactorizationCardGraphExact.factorization_eq_card_pow_dvd
#print axioms Peanlib.FactorizationCardGraphExact.factorization_eq_card_pow_dvd_of_lt
