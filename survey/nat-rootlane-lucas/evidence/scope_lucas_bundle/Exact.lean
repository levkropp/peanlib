import LucasNative
namespace Peanlib.LucasExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.LucasView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem generalNat {n k p:Nat} [Fact (factorPrime p)] :
    chooseNat n k % p = (chooseNat (n%p) (k%p) * chooseNat (n/p) (k/p)) % p := by
  have hp := (Fact.out : factorPrime p)
  have hpos := Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower _ hp)
  apply Stable.take; intro deny; apply Peanlib.LucasNative.laws
  intro app law
  have nz := chooseWitness app n k
  exact deny ((nModEqIff _ _ _).mp (law p (primePAFromValue _ hp) (n/p) (n%p) (k/p) (k%p) (chooseNat n k) (chooseNat (n%p) (k%p)) (chooseNat (n/p) (k/p)) ((nLtIff _ _).mpr (Nat.mod_lt _ hpos)) ((nLtIff _ _).mpr (Nat.mod_lt _ hpos)) (by rw [Peanlib.Compare.splitNat hpos n, Peanlib.Compare.splitNat hpos k]; exact nz) (chooseWitness app _ _) (chooseWitness app _ _)))
theorem generalInt {n k p:Nat} [Fact (factorPrime p)] :
    Int.ofNat (chooseNat n k % p) = Int.ofNat ((chooseNat (n%p) (k%p) * chooseNat (n/p) (k/p)) % p) :=
  congrArg Int.ofNat generalNat
theorem scaleNat {a b p:Nat} [Fact (factorPrime p)] :
    chooseNat (p*a) (p*b) % p = chooseNat a b % p := by
  have hp := (Fact.out : factorPrime p)
  have hpos := Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower _ hp)
  apply Stable.take; intro deny; apply Peanlib.LucasNative.laws
  intro app law
  have cz := chooseWitness app (p*a) (p*b)
  have cp : ChoosePA (p*a+0) (p*b+0) (chooseNat (p*a) (p*b)) := by rw [Nat.add_zero,Nat.add_zero]; exact cz
  have c0 : ChoosePA 0 0 1 := chooseWitness app 0 0
  have eq := (nModEqIff _ _ _).mp (law p (primePAFromValue _ hp) a 0 b 0 (chooseNat (p*a) (p*b)) 1 (chooseNat a b) ((nLtIff _ _).mpr hpos) ((nLtIff _ _).mpr hpos) cp c0 (chooseWitness app a b))
  exact deny (eq.trans (congrArg (fun x:Nat => x%p) (Nat.one_mul _)))
theorem scaleInt {a b p:Nat} [Fact (factorPrime p)] :
    Int.ofNat (chooseNat (p*a) (p*b) % p) = Int.ofNat (chooseNat a b % p) := congrArg Int.ofNat scaleNat
theorem powerScaleNat {k a b p:Nat} [Fact (factorPrime p)] :
    chooseNat (Nat.pow p k*a) (Nat.pow p k*b) % p = chooseNat a b % p := by
  induction k with
  | zero =>
    change chooseNat (1*a) (1*b) % p = chooseNat a b % p
    rw [Nat.one_mul, Nat.one_mul]
  | succ k ih =>
    have e : Nat.pow p (k+1) = p*Nat.pow p k := (show Nat.pow p (k+1) = Nat.pow p k*p from rfl).trans (Nat.mul_comm _ _)
    rw [e, Peanlib.Compare.mulAssoc, Peanlib.Compare.mulAssoc]
    exact scaleNat.trans ih
theorem powerScaleInt {k a b p:Nat} [Fact (factorPrime p)] :
    Int.ofNat (chooseNat (Nat.pow p k*a) (Nat.pow p k*b) % p) = Int.ofNat (chooseNat a b % p) := congrArg Int.ofNat powerScaleNat
end Peanlib.LucasExact
#print axioms Peanlib.LucasExact.generalNat
#print axioms Peanlib.LucasExact.generalInt


#print axioms Peanlib.LucasExact.scaleNat
#print axioms Peanlib.LucasExact.scaleInt
#print axioms Peanlib.LucasExact.powerScaleNat
#print axioms Peanlib.LucasExact.powerScaleInt



