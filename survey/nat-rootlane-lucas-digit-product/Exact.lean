import DigitNative
import LucasNative
namespace Peanlib.LucasDigitExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView Peanlib.LucasDigitView Peanlib.LucasView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem generalNat {n k p:Nat} [Fact (factorPrime p)] (a:Nat) :
    chooseNat n k % p=(chooseNat (n/Nat.pow p a) (k/Nat.pow p a) * rangeN (digit p n k) a)%p := by
  have hp := (Fact.out : factorPrime p)
  apply Stable.take; intro deny; apply Peanlib.LucasNative.laws
  intro app _other
  let w := Nat.pow p a
  exact deny ((nModEqIff _ _ _).mp (Peanlib.LucasDigitNative.laws p n k (primePAFromValue _ hp) a w (n/w) (k/w) (chooseNat n k) (chooseNat (n/w) (k/w)) (rangeN (digit p n k) a) (powerWitness app p a) (quotGraphPA n w) (quotGraphPA k w) (chooseWitness app n k) (chooseWitness app (n/w) (k/w)) (digitProdValue app p n k a)))
theorem generalInt {n k p:Nat} [Fact (factorPrime p)] (a:Nat) :
    Int.ofNat (chooseNat n k % p)=Int.ofNat ((chooseNat (n/Nat.pow p a) (k/Nat.pow p a) * rangeN (digit p n k) a)%p) := congrArg Int.ofNat (generalNat a)
theorem cleanDivSmall {m n:Nat} (h:n<m) : n/m=0 := by
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt n (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) h ((Peanlib.Compare.splitNat (Nat.lt_of_le_of_lt (Nat.zero_le _) h) n).trans ((Nat.zero_add n).symm.trans (congrArg (·+n) (Nat.mul_zero m).symm)))).1
theorem boundNat {n k p:Nat} [Fact (factorPrime p)] {a:Nat} (hn:n<Nat.pow p a) (hk:k<Nat.pow p a) :
    chooseNat n k %p=rangeN (digit p n k) a % p := by
  have e := generalNat (n:=n) (k:=k) (p:=p) a
  rw [cleanDivSmall hn,cleanDivSmall hk] at e
  change chooseNat n k %p=(1*rangeN (digit p n k) a)%p at e
  exact e.trans (congrArg (·%p) (Nat.one_mul _))
theorem boundInt {n k p:Nat} [Fact (factorPrime p)] {a:Nat} (hn:n<Nat.pow p a) (hk:k<Nat.pow p a) :
    Int.emod (Int.ofNat (chooseNat n k)) (Int.ofNat p)=Int.emod (rangeI (digit p n k) a) (Int.ofNat p) := by
  rw [rangeIValue]
  exact congrArg Int.ofNat (boundNat (n:=n) (k:=k) (p:=p) (a:=a) hn hk)
end Peanlib.LucasDigitExact
#print axioms Peanlib.LucasDigitExact.generalNat
#print axioms Peanlib.LucasDigitExact.generalInt
#print axioms Peanlib.LucasDigitExact.boundNat
#print axioms Peanlib.LucasDigitExact.boundInt


