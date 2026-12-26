import SignedRootProof
import NatGeometricMod
import FibAddSupport
import Mathlib.Data.Nat.ModEq
namespace RootExtract.CRT
open Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.IntXgcd Peanlib.ZModInt Peanlib.IntFibRecPort Peanlib.IntUnit
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem intModNat {n a b:Nat} : Nat.ModEq n a b ↔ Int.ModEq (Int.ofNat n) (Int.ofNat a) (Int.ofNat b) :=
  ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
theorem modFac (n a b:Int) (h:Int.ModEq n a b) : ∃ t:Int,a=b+n*t := by
  have e := (rawModEq (encode n) (encode a) (encode b)).mpr (by rw [decode_encode,decode_encode,decode_encode]; exact h)
  obtain ⟨t,et⟩ := (rawCongrDecode _ _ _).mp e
  rw [decode_encode,decode_encode,decode_encode] at et
  exact ⟨t,et⟩
theorem gcdPosCRT (n m:Nat) (hn:n≠0) : 0<Nat.gcd n m := by
  apply RootExtract.ScopeListSum.nPosNe
  intro h
  have d : 0∣n:=h ▸ (RootExtract.Compare.gcdGreatest n m).1
  obtain ⟨q,e⟩:=d
  exact hn (e.trans (Nat.zero_mul q))
theorem lcmPosCRT (n m:Nat) (hn:n≠0) (hm:m≠0) : 0<Nat.lcm n m := by
  apply RootExtract.ScopeListSum.nPosNe
  intro h
  have e:=RootExtract.Compare.lcmIdentity n m
  rw [h,Nat.mul_zero] at e
  exact (Nat.mul_eq_zero.mp e.symm).elim hn hm
theorem ratioProduct (U V A B G k:Int) (hg:G=U+V) (hb:B=A+G*k) :
    U*B+V*A=G*(A+U*k) := by
  calc
    _=U*(A+G*k)+V*A := congrArg (fun t=>U*t+V*A) hb
    _=(U*A+U*(G*k))+V*A := congrArg (·+V*A) (intMulAddClean U A (G*k))
    _=U*A+(U*(G*k)+V*A) := intAddAssocClean _ _ _
    _=U*A+(V*A+U*(G*k)) := congrArg (U*A+·) (intAddCommCF _ _)
    _=(U*A+V*A)+U*(G*k) := (intAddAssocClean _ _ _).symm
    _=(U+V)*A+G*(U*k) := by
      apply congrArg₂ Int.add (intAddMulCF _ _ _).symm
      exact (intMulAssocCF U G k).symm.trans ((congrArg (·*k) (intMulCommXCF U G)).trans (intMulAssocCF G U k))
    _=G*A+G*(U*k) := congrArg (fun x=>x*A+G*(U*k)) hg.symm
    _=G*(A+U*k) := (intMulAddClean _ _ _).symm
def crtInt (n m a b:Nat) : Int :=
  ((Int.ofNat n*Nat.gcdA n m*Int.ofNat b+Int.ofNat m*Nat.gcdB n m*Int.ofNat a)/Int.ofNat (Nat.gcd n m))
theorem crtIntMod (n m a b:Nat) (hn:n≠0) (h:Nat.ModEq (Nat.gcd n m) a b) :
    Int.ModEq (Int.ofNat n) (crtInt n m a b) (Int.ofNat a) ∧
    Int.ModEq (Int.ofNat m) (crtInt n m a b) (Int.ofNat b) := by
  let U:Int:=Int.ofNat n*Nat.gcdA n m
  let V:Int:=Int.ofNat m*Nat.gcdB n m
  let G:Int:=Int.ofNat (Nat.gcd n m)
  have gp:=gcdPosCRT n m hn
  have gn : G≠0 := fun e=>Nat.not_lt_zero _ (Eq.mp (congrArg (fun x:Nat=>0<x) (Int.ofNat.inj e)) gp)
  have hg : G=U+V := intGcdBezoutCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative n m
  have hm : Int.ModEq G (Int.ofNat a) (Int.ofNat b) := intModNat.mp h
  obtain ⟨k,ek⟩ := modFac G (Int.ofNat b) (Int.ofNat a) hm.symm
  obtain ⟨t,et⟩ := modFac G (Int.ofNat a) (Int.ofNat b) hm
  have eA : crtInt n m a b=Int.ofNat a+U*k := quotientUniqueExact gn (ratioProduct U V _ _ G k hg ek)
  have ea := intMulAssocCF (Int.ofNat n) (Nat.gcdA n m) k
  have eB : crtInt n m a b=Int.ofNat b+V*t := by
    apply quotientUniqueExact gn
    change U*Int.ofNat b+V*Int.ofNat a=G*(Int.ofNat b+V*t)
    exact (intAddCommCF _ _).trans (ratioProduct V U _ _ G t (hg.trans (intAddCommCF U V)) et)
  have eb := intMulAssocCF (Int.ofNat m) (Nat.gcdB n m) t
  exact ⟨intCongrOfDecomp _ _ _ _ (eA.trans (congrArg (Int.ofNat a+·) ea)),intCongrOfDecomp _ _ _ _ (eB.trans (congrArg (Int.ofNat b+·) eb))⟩
theorem remModDivisor (n m:Nat) (q:Int) (h:n∣m) :
    Int.ModEq (Int.ofNat n) q (q%Int.ofNat m) := by
  obtain ⟨k,hk⟩:=h
  have e : Int.ofNat m = Int.ofNat n*Int.ofNat k := congrArg Int.ofNat hk
  apply intCongrOfDecomp q (Int.ofNat n) (Int.ofNat k*(q/Int.ofNat m)) _
  exact (edivDecompose q (Int.ofNat m)).trans (congrArg (q%Int.ofNat m+·) ((congrArg (·*(q/Int.ofNat m)) e).trans (intMulAssocCF _ _ _)))
theorem crtRemRep (n m a b:Nat) (hn:n≠0) (hm:m≠0) (h:Nat.ModEq (Nat.gcd n m) a b) :
    ∃ r:Nat, (crtInt n m a b % Int.ofNat (Nat.lcm n m))=Int.ofNat r ∧
      r<Nat.lcm n m ∧ Nat.ModEq n r a ∧ Nat.ModEq m r b := by
  let L:=Nat.lcm n m
  let q:=crtInt n m a b
  have lp : 0<L:=lcmPosCRT n m hn hm
  obtain ⟨r,e,hr,_⟩:=remRep q (Int.ofNat L) lp
  have hnL : n∣L:=(RootExtract.Compare.lcmLeast n m).1
  have hmL : m∣L:=(RootExtract.Compare.lcmLeast n m).2.1
  have cn: Int.ModEq (Int.ofNat n) q (Int.ofNat r) := (show Int.ModEq (Int.ofNat n) q (q%Int.ofNat L) from remModDivisor n L q hnL).trans (congrArg (fun t=>t%Int.ofNat n) e)
  have cm: Int.ModEq (Int.ofNat m) q (Int.ofNat r) := (show Int.ModEq (Int.ofNat m) q (q%Int.ofNat L) from remModDivisor m L q hmL).trans (congrArg (fun t=>t%Int.ofNat m) e)
  have c:=crtIntMod n m a b hn h
  exact ⟨r,e,hr,intModNat.mpr (cn.symm.trans c.1),intModNat.mpr (cm.symm.trans c.2)⟩
theorem crtPairClean (n m a b:Nat) (hn:n≠0) (hm:m≠0) (h:Nat.ModEq (Nat.gcd n m) a b) :
    Nat.ModEq n (Int.toNat (crtInt n m a b%Int.ofNat (Nat.lcm n m))) a ∧
    Nat.ModEq m (Int.toNat (crtInt n m a b%Int.ofNat (Nat.lcm n m))) b := by
  obtain ⟨r,e,_,ha,hb⟩ := crtRemRep n m a b hn hm h
  rw [e];exact ⟨ha,hb⟩
theorem xgcdPairClean (n m:Nat) : Nat.xgcd n m=(Nat.gcdA n m,Nat.gcdB n m) := rfl
def cleanCRT (n m a b:Nat) (h:Nat.ModEq (Nat.gcd n m) a b) : { k // Nat.ModEq n k a ∧ Nat.ModEq m k b } :=
  if hn:n=0 then
    ⟨a,⟨rfl,by rw [hn,RootExtract.GeometricMod.gcdZeroLeftClean] at h;exact h⟩⟩
  else if hm:m=0 then
    ⟨b,⟨by rw [hm,gcdZeroRightCF] at h;exact h.symm,rfl⟩⟩
  else
    ⟨let (c,d):=Nat.xgcd n m; Int.toNat ((Int.ofNat n*c*Int.ofNat b+Int.ofNat m*d*Int.ofNat a)/Int.ofNat (Nat.gcd n m)%Int.ofNat (Nat.lcm n m)),by
      rw [xgcdPairClean]
      exact crtPairClean n m a b hn hm h⟩
end RootExtract.CRT
#print axioms RootExtract.CRT.crtIntMod
#print axioms RootExtract.CRT.crtRemRep
#print axioms RootExtract.CRT.cleanCRT
