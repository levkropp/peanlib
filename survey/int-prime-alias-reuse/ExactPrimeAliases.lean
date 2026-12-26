import IntPrimePort_prime_iff_natAbs_prime
import IntPrimePort_isCoprime_iff_nat_coprime
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare Peanlib.IntXgcd Peanlib.SignedMagnitude Peanlib.SignedBits
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem primeOfNat : ∀ {n : Nat}, iPrime (Int.ofNat n) ↔ znatPrime n := by
  intro n
  exact prime_iff_natAbs_prime

theorem natPrimeInt : ∀ {n : Nat}, znatPrime n ↔ iPrime (Int.ofNat n) := by
  intro n
  exact (primeOfNat (n:=n)).symm

theorem primeTwo : iPrime (2:Int) := primeOfNat.mpr (@of_decide_eq_true _ (primeDecMap 2) rfl)
theorem primeThree : iPrime (3:Int) := primeOfNat.mpr (@of_decide_eq_true _ (primeDecMap 3) rfl)

theorem coprimeGcd : ∀ {m n : Int}, icoprimeX m n ↔ Int.gcd m n=1 := by
  intro m n
  exact isCoprime_iff_nat_coprime

theorem natCoprimeInt : ∀ {m n : Nat}, icoprimeX (Int.ofNat m) (Int.ofNat n) ↔ Nat.Coprime m n := by
  intro m n
  exact isCoprime_iff_nat_coprime

theorem ratCoprime : ∀ (x : Rat), icoprimeX x.num (Int.ofNat x.den) := by
  intro x
  exact isCoprime_iff_nat_coprime.mpr x.reduced

theorem coprimeGcdA : ∀ {x y : Int}, icoprimeX x y → icoprimeX (Int.gcdA x y) y := by
  intro x y h
  have g : Int.gcd x y=1 := coprimeGcd.mp h
  have e := signedBezoutCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative x y
  refine ⟨x,Int.gcdB x y,?_⟩
  exact (congrArg (fun t : Int=>x*Int.gcdA x y+t) (intMulCommXCF (Int.gcdB x y) y)).trans (e.symm.trans (congrArg Int.ofNat g))

theorem coprimeGcdB : ∀ {x y : Int}, icoprimeX x y → icoprimeX (Int.gcdB x y) x := by
  intro x y h
  have g : Int.gcd x y=1 := coprimeGcd.mp h
  have e := signedBezoutCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative x y
  refine ⟨y,Int.gcdA x y,?_⟩
  exact (intAddCommCF _ _).trans ((congrArg (fun t : Int=>t+y*Int.gcdB x y) (intMulCommXCF (Int.gcdA x y) x)).trans (e.symm.trans (congrArg Int.ofNat g)))
end Peanlib.IntPrimePort
#print axioms Peanlib.IntPrimePort.primeOfNat
#print axioms Peanlib.IntPrimePort.natPrimeInt
#print axioms Peanlib.IntPrimePort.primeTwo
#print axioms Peanlib.IntPrimePort.primeThree
#print axioms Peanlib.IntPrimePort.coprimeGcd
#print axioms Peanlib.IntPrimePort.natCoprimeInt
#print axioms Peanlib.IntPrimePort.ratCoprime
#print axioms Peanlib.IntPrimePort.coprimeGcdA
#print axioms Peanlib.IntPrimePort.coprimeGcdB
