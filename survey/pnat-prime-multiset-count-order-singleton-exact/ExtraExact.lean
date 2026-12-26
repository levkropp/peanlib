import OrderExact
namespace Peanlib.PNatFactorExtraExact
open Peanlib.ScopeListSum Peanlib.PNatFactorsView Peanlib.PNatFactorsExact Peanlib.PNatFactorFactory Peanlib.PNatFactorCountView Peanlib.PNatFactorOrderExact
set_option maxHeartbeats 64000000
theorem factorMono {m n:PNat} (h:pDvd m n) : List.Subperm (factorPrimeList m) (factorPrimeList n) := factorLe.mpr h

theorem singletonPrime (p:CleanPrimes) (q:Nat) (h:q∈[p.val]) : factorPrime q := by
  cases memSplit h with
  | inl he=>exact he.symm ▸ p.property
  | inr hn=>cases hn

theorem singletonProd (p:CleanPrimes) : pProd [primeToP p]=primeToP p := by
  apply Subtype.eq
  change (pProd [primeToP p]).val=p.val
  exact (natProd [p.val] (singletonPrime p)).trans (Nat.mul_one p.val)
end Peanlib.PNatFactorExtraExact
#print axioms Peanlib.PNatFactorExtraExact.factorMono
#print axioms Peanlib.PNatFactorExtraExact.singletonProd
