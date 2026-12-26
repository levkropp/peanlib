import ZModUnitSupport
import IntGcdSupport
import Mathlib.Data.ZMod.Coprime
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.SignedMagnitude Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem primeNatDvdCF (p d:Nat) (hp:znatPrime p) (hd:d∣p) : d=1∨d=p := by
  obtain ⟨q,e⟩:=hd
  cases hp.isUnit_or_isUnit (a:=d) (b:=q) e with
  | inl u => exact Or.inl ((znatUnitOneCF d).mp u)
  | inr u =>
    have Q:q=1:=(znatUnitOneCF q).mp u
    rw [Q,Nat.mul_one] at e
    exact Or.inr e.symm

theorem primeGcdDvdCF (p a:Nat) (hp:znatPrime p) : p∣a↔Nat.gcd a p≠1 := by
  have G:=gcdGreatest a p
  constructor
  · intro d e
    have K:p∣Nat.gcd a p:=G.2.2 p d (dvdSelf p)
    rw [e] at K
    have le:p≤1:=dvdSmaller K (fun h=>Nat.noConfusion h)
    exact Nat.not_lt_of_ge le (znatPrimeLowerCF p hp)
  · intro h
    cases primeNatDvdCF p (Nat.gcd a p) hp G.2.1 with
    | inl e => exact False.elim (h e)
    | inr e => exact e ▸ G.1

theorem zmodPrimeGcdCF (S:NatSplitCert) (a:Int) (p:Nat) (hp:znatPrime p) :
    zint p a=zzero p ↔ a.gcd (p:Int)≠1 :=
  (signedCastDvdCF S p a).trans ((dvdMagnitudeCF (p:Int) a).trans (primeGcdDvdCF p a.natAbs hp))

theorem zintPowCF (S:NatSplitCert) (n:Nat) (a:Int) (k:Nat) :
    zint n (Int.pow a k)=zpow n k (zint n a) := by
  induction k with
  | zero => rw [intPowZeroCF,zpowZeroCF];exact zintOneCF n
  | succ k ih =>
    rw [intPowSuccCF S,zpowSuccCF,zintMulCF S,ih]

theorem zcastPowCF (S:NatSplitCert) (n a k:Nat) : zpow n k (zcast n a)=zcast n (Nat.pow a k) := by
  rw [←signedCastNatCF n a,←zintPowCF S]
  exact signedCastNatCF n (Nat.pow a k)

theorem zmodPowValCF (S:NatSplitCert) (n k:Nat) (a:ZMod n) (hn:n≠0) :
    (zpow n k a).val=Nat.pow a.val k%n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
    have E:zcast m.succ a.val=a:=(signedCastNatCF _ _).symm.trans (castRightInverseCF S m.succ a)
    exact congrArg Fin.val ((congrArg (zpow m.succ k) E.symm).trans (zcastPowCF S _ _ _))

theorem zmodPowSmallCF (S:NatSplitCert) (n k:Nat) (a:ZMod n) (hn:1<n) (h:Nat.pow a.val k<n) :
    (zpow n k a).val=Nat.pow a.val k :=
  (zmodPowValCF S n k a (Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ 0) hn))).trans (smallModPACF S _ _ h)

theorem zmodPowLeCF (S:NatSplitCert) (n k:Nat) (a:ZMod n) (hn:1<n) :
    (zpow n k a).val≤Nat.pow a.val k := by
  have hp:0<n:=Nat.lt_trans (Nat.zero_lt_succ 0) hn
  rw [zmodPowValCF S n k a (Nat.ne_of_gt hp)]
  exact Nat.le.intro ((Nat.add_comm _ _).trans (splitNat hp (Nat.pow a.val k)))

theorem natPowAddCF (p m n:Nat) : Nat.pow p (m+n)=Nat.pow p m*Nat.pow p n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih =>
    change Nat.pow p (m+n)*p=Nat.pow p m*(Nat.pow p n*p)
    rw [ih]
    exact Peanlib.Compare.mulAssoc _ _ _

theorem zmodNatPowZeroCF (S:NatSplitCert) (p m n:Nat) (h:n≤m) :
    zpow (Nat.pow p n) m (zcast (Nat.pow p n) p)=zzero (Nat.pow p n) := by
  rw [zcastPowCF S]
  have E:zcast (Nat.pow p n) 0=zzero (Nat.pow p n):=(signedCastNatCF _ _).symm.trans (zintZeroCF _)
  apply ((natCastEqCF S _ _ _).mpr ?_).trans E
  obtain ⟨k,e⟩:=Nat.le.dest h
  have D:Nat.pow p n∣Nat.pow p m:=⟨Nat.pow p k,e.symm ▸ natPowAddCF p n k⟩
  exact ((dvdMod _ _).mp D).trans ((dvdMod _ _).mp (dvdToZero _)).symm

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.zmodPrimeGcdCF
#print axioms Peanlib.ZModInt.zintPowCF
#print axioms Peanlib.ZModInt.zmodPowSmallCF
#print axioms Peanlib.ZModInt.zmodPowLeCF
#print axioms Peanlib.ZModInt.zmodNatPowZeroCF
