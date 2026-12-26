import NatRootProof
import IntPrimeSupport
namespace RootExtract.ScopeListSum
theorem naturalPowerExtract (a b c k : Nat) (hk:0<k) (hg:Nat.gcd a b=1)
    (h:a*b=Nat.pow c k) : ∃ r, a=Nat.pow r k := by
  by_cases ha:a=0
  · exact ⟨0,ha.trans (Nat.zero_pow hk).symm⟩
  by_cases hb:b=0
  · have hd := (RootExtract.Compare.gcdGreatest a b).2.2 a (RootExtract.Compare.dvdSelf a) (hb.symm ▸ RootExtract.Compare.dvdToZero a)
    rw [hg] at hd
    have one := RootExtract.Compare.dvdEqual hd (show 1∣a from ⟨a,(Nat.one_mul _).symm⟩)
    exact ⟨1,one.trans (Nat.one_pow _).symm⟩
  by_cases hc:c=0
  · have z : Nat.pow 0 k = 0 := Nat.zero_pow hk
    rw [hc,z] at h
    exact False.elim ((Nat.mul_eq_zero.mp h).elim ha hb)
  exact naturalPowerExtractNonzero a b c k ha hb hc hg h
end RootExtract.ScopeListSum

namespace Peanlib.SignedRoot
open Peanlib.IntPrime Peanlib.IntUnit Peanlib.IntXgcd Peanlib.ZModInt Peanlib.SignedMagnitude Peanlib.SignedBits Peanlib.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem natCastPowCF (S:NatSplitCert) (a k:Nat) : Int.pow (Int.ofNat a) k = Int.ofNat (Nat.pow a k) := by
  induction k with
  | zero=>exact intPowZeroCF _
  | succ k ih=>rw [intPowSuccCF S,ih];rfl
theorem intMulNegCF (a b:Int) : a*(-b)= -(a*b) :=
  (intMulCommXCF a (-b)).trans ((intNegMulXCF b a).trans (congrArg Int.neg (intMulCommXCF b a)))
theorem doubleNegMulCF (a b:Int) : (-a)*(-b)=a*b := by
  rw [intNegMulXCF,intMulNegCF,intNegNegCF]
theorem negCastPowPair (S:NatSplitCert) (a n:Nat) :
    Int.pow (-Int.ofNat a) (n+n)=Int.ofNat (Nat.pow a (n+n)) ∧
    Int.pow (-Int.ofNat a) (n+n+1) = -Int.ofNat (Nat.pow a (n+n+1)) := by
  induction n with
  | zero=>
    have e := intPowZeroCF (-Int.ofNat a)
    refine ⟨e,?_⟩
    change Int.pow (-Int.ofNat a) 1 = -Int.ofNat (Nat.pow a 1)
    rw [intPowSuccCF S,e]
    have e1 := intMulCommXCF 1 (-Int.ofNat a)
    rw [intMulOneCF] at e1
    exact e1.trans (congrArg (fun r:Nat=>-Int.ofNat r) (Nat.one_mul a).symm)
  | succ n ih =>
    have idx : n.succ+n.succ = (n+n+1)+1 := congrArg Nat.succ (Nat.succ_add n n)
    rw [idx]
    have ev : Int.pow (-Int.ofNat a) ((n+n+1)+1) = Int.ofNat (Nat.pow a ((n+n+1)+1)) := by
      rw [intPowSuccCF S,ih.2,doubleNegMulCF]
      rfl
    refine ⟨ev,?_⟩
    rw [intPowSuccCF S,ev,intMulNegCF]
    rfl
theorem signedRootUpToSign (S:NatSplitCert) (a b c:Int) (k:Nat) (hk:0<k)
    (hg:Int.gcd a b=1) (h:a*b=Int.pow c k) : ∃ r:Int,a=Int.pow r k ∨ a= -Int.pow r k := by
  have hn : a.natAbs*b.natAbs=Nat.pow c.natAbs k :=
    (natAbsMulCF a b).symm.trans ((congrArg Int.natAbs h).trans (absPowCF S c k))
  obtain ⟨r,hr⟩ := RootExtract.ScopeListSum.naturalPowerExtract a.natAbs b.natAbs c.natAbs k hk hg hn
  refine ⟨Int.ofNat r,?_⟩
  have e := natCastPowCF S r k
  cases a with
  | ofNat n=>exact Or.inl ((congrArg Int.ofNat hr).trans e.symm)
  | negSucc n=>
    have ee : Int.negSucc n = -(Int.ofNat (n+1)) := rfl
    exact Or.inr (ee.trans ((congrArg (fun t:Nat=>-Int.ofNat t) hr).trans (congrArg Int.neg e.symm)))
theorem signedExtractionOddGcd (S:NatSplitCert) (a b c:Int) (k:Nat)
    (hk : ∃ n:Nat,k=2*n+1) (hg:Int.gcd a b=1) (h:a*b=Int.pow c k) : ∃ r:Int,a=Int.pow r k := by
  obtain ⟨n,kn⟩:=hk
  have kn' : k=n+n+1 := kn.trans (congrArg (·+1) ((Nat.mul_comm 2 n).trans ((Nat.mul_succ n 1).trans (congrArg (·+n) (Nat.mul_one n)))))
  have kp : 0<k := kn' ▸ Nat.succ_pos (n+n)
  have hn : a.natAbs*b.natAbs=Nat.pow c.natAbs k :=
    (natAbsMulCF a b).symm.trans ((congrArg Int.natAbs h).trans (absPowCF S c k))
  obtain ⟨r,hr⟩ := RootExtract.ScopeListSum.naturalPowerExtract a.natAbs b.natAbs c.natAbs k kp hg hn
  cases a with
  | ofNat m=>exact ⟨Int.ofNat r,(congrArg Int.ofNat hr).trans (natCastPowCF S r k).symm⟩
  | negSucc m=>
    refine ⟨-Int.ofNat r,?_⟩
    have e : Int.pow (-Int.ofNat r) k = -Int.ofNat (Nat.pow r k) := by rw [kn']; exact (negCastPowPair S r n).2
    exact (show Int.negSucc m= -Int.ofNat (m+1) from rfl).trans ((congrArg (fun t:Nat=>-Int.ofNat t) hr).trans e.symm)
end Peanlib.SignedRoot
#print axioms RootExtract.ScopeListSum.naturalPowerExtract
#print axioms Peanlib.SignedRoot.signedRootUpToSign
#print axioms Peanlib.SignedRoot.signedExtractionOddGcd
