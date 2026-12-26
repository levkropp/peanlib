import IntBitSupport
import Mathlib.Data.BitVec
namespace Peanlib.SignedBits
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare

theorem pow2PosCF (w:Nat) : 0<Nat.pow 2 w := by
  induction w with
  | zero => decide
  | succ w ih => exact Nat.mul_pos ih (Nat.succ_pos 1)

def cleanFinCast (w:Nat) (z:Int) : Fin (Nat.pow 2 w) :=
  let m:=Nat.pow 2 w
  if 0≤z then ⟨z.natAbs%m,Nat.mod_lt _ (pow2PosCF w)⟩
  else ⟨(m-z.natAbs%m)%m,Nat.mod_lt _ (pow2PosCF w)⟩

theorem cleanBVBoundCF (w:Nat) (z:Int) : (z%Int.ofNat (Nat.pow 2 w)).toNat<Nat.pow 2 w := by
  obtain ⟨r,e,hr,_⟩ := remRep z (Int.ofNat (Nat.pow 2 w)) (pow2PosCF w)
  rw [e]
  exact hr

def cleanBitVecCast (w:Nat) (z:Int) : BitVec w :=
  BitVec.ofFin ⟨(z%Int.ofNat (Nat.pow 2 w)).toNat,cleanBVBoundCF w z⟩

theorem finEqCF {n:Nat} (a b:Fin n) (h:a.val=b.val) : a=b := by
  cases a;cases b;cases h;rfl

theorem bvEqCF {w:Nat} (a b:BitVec w) (h:a.toFin=b.toFin) : a=b := by
  cases a;cases b;cases h;rfl

theorem succRemCF (H:NatSplitCert) (m a:Nat) (hm:0<m) :
    (m-(a+1)%m)%m=m-(a%m+1) := by
  let q:=a/m
  let r:=a%m
  have E:=splitNat hm a
  have hr:r.succ≤m := Nat.mod_lt a hm
  by_cases h:r+1=m
  · have S:m*(q+1)+0=a+1 := by
      calc
        _ = m*q+m := (Nat.add_zero _).trans (Nat.mul_succ m q)
        _ = m*q+(r+1) := congrArg (fun x=>m*q+x) h.symm
        _ = (m*q+r)+1 := (Nat.add_assoc _ _ _).symm
        _ = _ := congrArg (fun x=>x+1) E
    have U:= ((recoverSplit m ((a+1)/m) (q+1) ((a+1)%m) 0).mp
      (H m ((a+1)/m) (q+1) ((a+1)%m) 0 ((negLeIff _ _).mpr (Nat.mod_lt _ hm)) ((negLeIff _ _).mpr hm))).mp
      ((splitNat hm (a+1)).trans S.symm)
    change (m-(a+1)%m)%m=m-(r+1)
    rw [U.2,h,Nat.sub_zero]
    have a0: m%m=0 := (dvdMod m m).mp (dvdSelf m)
    rw [a0,Nat.sub_self]
  · have hh:r+1<m:= Nat.lt_of_le_of_ne hr h
    have S:m*q+(r+1)=a+1 := (Nat.add_assoc _ _ _).symm.trans (congrArg (fun x=>x+1) E)
    have U:= ((recoverSplit m ((a+1)/m) q ((a+1)%m) (r+1)).mp
      (H m ((a+1)/m) q ((a+1)%m) (r+1) ((negLeIff _ _).mpr (Nat.mod_lt _ hm)) ((negLeIff _ _).mpr hh))).mp
      ((splitNat hm (a+1)).trans S.symm)
    change (m-(a+1)%m)%m=m-(r+1)
    rw [U.2]
    exact modSmallCF (Nat.sub_lt hm (Nat.succ_pos _))

theorem finBvCastCF (H:NatSplitCert) (w:Nat) (z:Int) :
    (cleanBitVecCast w z).toFin=cleanFinCast w z := by
  apply finEqCF
  let m:=Nat.pow 2 w
  cases z with
  | ofNat z =>
    unfold cleanFinCast
    have h:0≤Int.ofNat z := Int.ofNat_nonneg z
    rw [if_pos h]
    rfl
  | negSucc z =>
    unfold cleanFinCast
    have h:¬ 0≤Int.negSucc z := fun q=>by cases q
    rw [if_neg h]
    change (Int.subNatNat m (z%m+1)).toNat=(m-(z+1)%m)%m
    rw [negRemAsNat z m (pow2PosCF w)]
    exact (succRemCF H m z (pow2PosCF w)).symm


theorem bvToNatInjectiveCF (H:NatSplitCert) {w:Nat} {a b:BitVec w} (h:a.toNat=b.toNat) : a=b := by
  let m:=Nat.pow 2 w
  let A:=a.toNat
  let B:=b.toNat
  have E:m*0+A=m*0+B := congrArg (fun z=>m*0+z) h
  have z := ((recoverSplit m 0 0 A B).mp (H m 0 0 A B ((negLeIff _ _).mpr a.toFin.isLt) ((negLeIff _ _).mpr b.toFin.isLt))).mp E
  exact bvEqCF a b (finEqCF a.toFin b.toFin z.2)

theorem bvToFinInjectiveCF (H:NatSplitCert) {w:Nat} {a b:BitVec w} (h:a.toFin=b.toFin) : a=b :=
  bvToNatInjectiveCF H (congrArg Fin.val h)
end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.pow2PosCF
#print axioms Peanlib.SignedBits.cleanFinCast
#print axioms Peanlib.SignedBits.cleanBVBoundCF
#print axioms Peanlib.SignedBits.cleanBitVecCast
#print axioms Peanlib.SignedBits.finEqCF
#print axioms Peanlib.SignedBits.bvEqCF
#print axioms Peanlib.SignedBits.succRemCF
#print axioms Peanlib.SignedBits.finBvCastCF

#print axioms Peanlib.SignedBits.bvToNatInjectiveCF
#print axioms Peanlib.SignedBits.bvToFinInjectiveCF
