import ZModExtBridge
import BitVecSupport
namespace Peanlib.ZModInt
open Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

def zint (n:Nat) : Int→ZMod n :=
  Nat.casesOn n id (fun m a=>
    if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩
    else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def zout (n:Nat) : ZMod n→Int :=
  Nat.casesOn n id (fun m a=>Int.ofNat a.val)

theorem zoutInjectiveCF {n:Nat} (a b:ZMod n) (h:zout n a=zout n b) : a=b := by
  cases n with
  | zero => exact h
  | succ n => exact finEqCF _ _ (Int.ofNat.inj h)

theorem signedCastOutCF (H:NatSplitCert) (n:Nat) (a:Int) :
    zout n (zint n a)=a%(n:Int) := by
  cases n with
  | zero => exact (remZero a 0 rfl).symm
  | succ m =>
    cases a with
    | ofNat a =>
      change Int.ofNat ((if 0≤Int.ofNat a then (⟨a%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-a%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val)=_
      have h:0≤Int.ofNat a:=Int.ofNat_nonneg _
      rw [if_pos h];rfl
    | negSucc a =>
      have h:¬0≤Int.negSucc a:=fun q=>by cases q
      change Int.ofNat ((if 0≤Int.negSucc a then (⟨(a+1)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ) else ⟨(m.succ-(a+1)%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val)=_
      rw [if_neg h]
      exact (congrArg Int.ofNat (succRemCF H m.succ a (Nat.succ_pos m))).trans (negRemAsNat a m.succ (Nat.succ_pos m)).symm

theorem signedCastEqCF (H:NatSplitCert) (n:Nat) (a b:Int) :
    zint n a=zint n b ↔ Int.ModEq (n:Int) a b := by
  constructor
  · intro h
    exact (signedCastOutCF H n a).symm.trans ((congrArg (zout n) h).trans (signedCastOutCF H n b))
  · intro h
    exact zoutInjectiveCF _ _ ((signedCastOutCF H n a).trans ((show a%(n:Int)=b%(n:Int) from h).trans (signedCastOutCF H n b).symm))

theorem zintZeroCF (n:Nat) : zint n 0=zzero n := by cases n <;> rfl

theorem signedCastDvdCF (H:NatSplitCert) (n:Nat) (a:Int) : zint n a=zzero n ↔ (n:Int)∣a := by
  rw [←zintZeroCF]
  have B: Int.ModEq (n:Int) a 0 ↔ (n:Int)∣a :=
    (modEqBridge (natCode n) (encode a) (natCode 0) (natCode_correct n) (decode_encode a) (natCode_correct 0)).symm.trans
      (dvdBridge (natCode n) (encode a) (natCode_correct n) (decode_encode a))
  exact (signedCastEqCF H n a 0).trans B

theorem signedCastNatCF (n a:Nat) : zint n (a:Int)=zcast n a := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0≤Int.ofNat a then (⟨a%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin n.succ) else ⟨(n.succ-a%n.succ)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)=_
    have h:0≤Int.ofNat a:=Int.ofNat_nonneg _
    rw [if_pos h];rfl

theorem castRightInverseCF (H:NatSplitCert) (n:Nat) (a:ZMod n) : zint n (zout n a)=a := by
  cases n with
  | zero => rfl
  | succ n =>
    let m:=n.succ
    let r:=a.val
    change zint m (Int.ofNat r)=a
    rw [show zint m (Int.ofNat r)=zcast m r from signedCastNatCF m r]
    apply (posCastVal a (Nat.succ_pos n)).mpr
    have E:= (splitNat (Nat.succ_pos n) r).trans (show r=m*0+r by rw [Nat.mul_zero,Nat.zero_add])
    have U:= ((recoverSplit m (r/m) 0 (r%m) r).mp
        (H m (r/m) 0 (r%m) r ((negLeIff _ _).mpr (Nat.mod_lt r (Nat.succ_pos n))) ((negLeIff _ _).mpr a.isLt))).mp E
    exact U.2

theorem signedCastModCF (H:NatSplitCert) (n:Nat) (a:Int) : zint n (a%(n:Int))=zint n a := by
  apply (signedCastEqCF H n _ _).mpr
  cases n with
  | zero =>
    change (a%0)%0=a%0
    exact remZero (a%0) 0 rfl
  | succ n =>
    have hn : (Int.ofNat n.succ)≠0 := fun e=>Nat.noConfusion (Int.ofNat.inj e)
    have B:=intRemBound a (Int.ofNat n.succ) hn
    exact remFixed B.1 B.2

theorem signedCastValCF (H:NatSplitCert) (n:Nat) (hn:n≠0) (a:Int) :
    (Int.ofNat (zint n a).val)=a%(n:Int) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n => exact signedCastOutCF H n.succ a

theorem signedCastEqDecompCF (H:NatSplitCert) (n:Nat) (hn:n≠0) (a:Int) (z:ZMod n) :
    zint n a=z ↔ ∃ k:Int, a=(z.val:Int)+(n:Int)*k := by
  constructor
  · intro e
    refine ⟨a/(n:Int),?_⟩
    rw [←e]
    change a=Int.ofNat (zint n a).val+(n:Int)*(a/(n:Int))
    rw [signedCastValCF H n hn]
    exact edivDecompose a (n:Int)
  · rintro ⟨k,e⟩
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n =>
      have D:=intCongrOfDecomp a (n.succ:Int) k (z.val:Int) e
      exact ((signedCastEqCF H n.succ a _).mpr D).trans (castRightInverseCF H n.succ z)


theorem natCastEqCF (H:NatSplitCert) (n a b:Nat) : zcast n a=zcast n b ↔ a%n=b%n := by
  rw [←signedCastNatCF n a,←signedCastNatCF n b]
  refine (signedCastEqCF H n (a:Int) (b:Int)).trans ?_
  change Int.ofNat (a%n)=Int.ofNat (b%n) ↔ a%n=b%n
  exact ⟨Int.ofNat.inj,congrArg Int.ofNat⟩
end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.zint
#print axioms Peanlib.ZModInt.zout
#print axioms Peanlib.ZModInt.zoutInjectiveCF
#print axioms Peanlib.ZModInt.signedCastOutCF
#print axioms Peanlib.ZModInt.signedCastEqCF
#print axioms Peanlib.ZModInt.zintZeroCF
#print axioms Peanlib.ZModInt.signedCastDvdCF
#print axioms Peanlib.ZModInt.signedCastNatCF
#print axioms Peanlib.ZModInt.castRightInverseCF
#print axioms Peanlib.ZModInt.signedCastModCF
#print axioms Peanlib.ZModInt.signedCastValCF
#print axioms Peanlib.ZModInt.signedCastEqDecompCF

#print axioms Peanlib.ZModInt.natCastEqCF
