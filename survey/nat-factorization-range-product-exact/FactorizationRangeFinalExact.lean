import FactorizationRangeReplay
import FactorizationRangeGraphBase
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
namespace Peanlib.FactorizationRangeGraphExact
open Peanlib.KummerExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem fullRangeLaw : RangeLaw := FactorizationRangeReplay.exportedNegative

theorem prod_pow_factorization_choose (n k:Nat) (hkn:k≤n) :
    fullRangeProd (chooseNat n k) (n+1)=chooseNat n k := chooseProdGraph fullRangeLaw n k hkn

theorem prod_pow_factorization_centralBinom (n:Nat) :
    fullRangeProd (chooseNat (2*n) n) (2*n+1)=chooseNat (2*n) n := by
  have twoN:2*n=n+n := (Nat.mul_comm 2 n).trans ((Nat.mul_succ n 1).trans (congrArg (·+n) (Nat.mul_one n)))
  have hn:n≤2*n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq twoN.symm)
  exact chooseProdGraph fullRangeLaw (2*n) n hn

theorem prod_pow_prime_padicValNat (n:Nat) (hn:n≠0) (m:Nat) (pr:n<m) :
    filteredRangeProd n m=n := primeProdGraph fullRangeLaw n m hn pr
end Peanlib.FactorizationRangeGraphExact
#print axioms Peanlib.FactorizationRangeGraphExact.fullRangeLaw
#print axioms Peanlib.FactorizationRangeGraphExact.prod_pow_factorization_choose
#print axioms Peanlib.FactorizationRangeGraphExact.prod_pow_factorization_centralBinom
#print axioms Peanlib.FactorizationRangeGraphExact.prod_pow_prime_padicValNat
