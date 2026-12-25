import ZModFactorSupport
import ZModMapHomExact
import PrimeSetMembership
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.ZModPrimeFinite Peanlib.ZModBridge
theorem zprimeSetNonUnitCF (S:NatSplitCert) (C:XgcdStepCert) (n p:Nat) (h:cleanPrimeSetMem n p) :
    ¬zunit n (zcast n p) := by
  obtain ⟨hp,hd⟩:=cleanPrimeSetMemFacts h
  have hp':znatPrime p:=hp
  intro U
  exact (zmodPrimeUnitCF S C n p hp').mp U hd
end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.zprimeSetNonUnitCF
