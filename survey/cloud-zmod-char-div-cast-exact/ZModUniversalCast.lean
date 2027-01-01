import IntCastArithmeticPort
import GraphHost
import Mathlib.Data.ZMod.Basic
namespace Peanlib.CloudZModUniversalCast
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
set_option linter.unusedSectionVars false
def zcastC {R:Type u} [AddGroupWithOne R] (n:Nat) : ZMod n→R := Nat.casesOn n Int.cast (fun _ a => Nat.cast a.val)
def zNat (n:Nat) : Nat → ZMod n := Nat.casesOn n Int.ofNat (fun m k=>⟨k%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zOne (n:Nat) : ZMod n := Nat.casesOn n (Int.ofNat 1) (fun m=>⟨1%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zAdd (n:Nat) : ZMod n→ZMod n→ZMod n :=
  Nat.casesOn n Int.add (fun m a b=>⟨(a.val+b.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zMul (n:Nat) : ZMod n→ZMod n→ZMod n :=
  Nat.casesOn n Int.mul (fun m a b=>⟨(a.val*b.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zNeg (n:Nat) : ZMod n→ZMod n :=
  Nat.casesOn n Int.neg (fun m a=>⟨(m.succ-a.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zSub (n:Nat) : ZMod n→ZMod n→ZMod n :=
  Nat.casesOn n Int.sub (fun m a b=>⟨((m.succ-b.val)+a.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def zInt (n:Nat) : Int→ZMod n :=
  Nat.casesOn n id (fun m a =>
    if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩
    else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
section Cast
variable {n:Nat}
variable {R:Type u} [g:Ring R]
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
variable {m:Nat} [CharP R m]
private theorem castModCF (h:m∣n) (k:Nat) : ((k%n:Nat):R)=(k:R) := by
  cases n with
  | zero => exact congrArg (Nat.cast:Nat→R) (modZero k)
  | succ n =>
    have hn : ((n.succ:Nat):R)=0 := (CharP.cast_eq_zero_iff R m n.succ).mpr h
    have e:=congrArg (Nat.cast:Nat→R) (splitNat (Nat.succ_pos n) k)
    rw [nAdd,nMul,hn,zero_mul,zero_add] at e
    exact e
theorem castNatCF (h:m∣n) (k:Nat) : zcastC n (zNat n k)=(k:R) := by
  cases n with
  | zero => exact ofNatCF k
  | succ n=>exact castModCF h k
theorem castOneCF (h:m∣n) : (zcastC n (zOne n):R)=1 := by
  cases n with
  | zero=>exact (ofNatCF 1).trans Nat.cast_one
  | succ n=>exact (castModCF h 1).trans Nat.cast_one
theorem castAddCF (h:m∣n) (a b:ZMod n) : (zcastC n (zAdd n a b):R)=zcastC n a+zcastC n b := by
  cases n with
  | zero=>exact iAdd a b
  | succ n=>exact (castModCF h (a.val+b.val)).trans (nAdd _ _)
theorem castMulCF (h:m∣n) (a b:ZMod n) : (zcastC n (zMul n a b):R)=zcastC n a*zcastC n b := by
  cases n with
  | zero=>exact iMul a b
  | succ n=>exact (castModCF h (a.val*b.val)).trans (nMul _ _)
theorem castNegCF (h:m∣n) (a:ZMod n) : (zcastC n (zNeg n a):R)= -zcastC n a := by
  cases n with
  | zero=>exact iNeg a
  | succ n=>
    change ((⟨(n.succ-a.val)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin n.succ).val:R)= -(a.val:R)
    rw [castModCF h,nSub (R:=R) (show a.val≤n.succ from Nat.le_of_lt a.isLt)]
    have e:((n.succ:Nat):R)=0:=(CharP.cast_eq_zero_iff R m n.succ).mpr h
    rw [e,zero_sub]
theorem castSubCF (h:m∣n) (a b:ZMod n) : (zcastC n (zSub n a b):R)=zcastC n a-zcastC n b := by
  cases n with
  | zero=>exact iSub a b
  | succ n=>
    -- Restore the actual supplied cast, not natural truncated subtraction.
    change ((((n.succ-b.val)+a.val)%n.succ:Nat):R)=(a.val:R)-(b.val:R)
    rw [castModCF h,nAdd,nSub (R:=R) (show b.val≤n.succ from Nat.le_of_lt b.isLt)]
    have e:((n.succ:Nat):R)=0:=(CharP.cast_eq_zero_iff R m n.succ).mpr h
    rw [e,zero_sub,add_comm,sub_eq_add_neg]
theorem castIntCF (h:m∣n) (a:Int) : (zcastC n (zInt n a):R)=(a:R) := by
  cases n with
  | zero=>rfl
  | succ n=>
    cases a with
    | ofNat a=>
      change (((if 0≤Int.ofNat a then (⟨a%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin n.succ) else ⟨(n.succ-a%n.succ)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val:Nat):R)= _
      have ha:0≤Int.ofNat a:=Int.natCast_nonneg _
      rw [if_pos ha]
      exact (castModCF h a).trans (ofNatCF a).symm
    | negSucc a=>
      change (((if 0≤Int.negSucc a then (⟨a.succ%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin n.succ) else ⟨(n.succ-a.succ%n.succ)%n.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val:Nat):R)= _
      have ha:¬0≤Int.negSucc a:=fun e=>by cases e
      rw [if_neg ha]
      change ((((n.succ-a.succ%n.succ)%n.succ:Nat):R))= (Int.negSucc a:R)
      rw [castModCF h,nSub (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))),castModCF h,negSuccCF]
      have e:((n.succ:Nat):R)=0:=(CharP.cast_eq_zero_iff R m n.succ).mpr h
      rw [e,zero_sub]
end Cast
section EqChar
variable {n:Nat} {R:Type u} [g:Ring R] [CharP R n]
private theorem dSelf (n:Nat) : n∣n := ⟨1,(Nat.mul_one n).symm⟩
theorem castOneEq : (zcastC n (zOne n):R)=1 := castOneCF (dSelf n)
theorem castAddEq (a b:ZMod n) : (zcastC n (zAdd n a b):R)=zcastC n a+zcastC n b := castAddCF (dSelf n) a b
theorem castMulEq (a b:ZMod n) : (zcastC n (zMul n a b):R)=zcastC n a*zcastC n b := castMulCF (dSelf n) a b
theorem castSubEq (a b:ZMod n) : (zcastC n (zSub n a b):R)=zcastC n a-zcastC n b := castSubCF (dSelf n) a b
theorem castNatEq (k:Nat) : zcastC n (zNat n k)=(k:R) := castNatCF (dSelf n) k
theorem castIntEq (k:Int) : (zcastC n (zInt n k):R)=(k:R) := castIntCF (dSelf n) k
end EqChar
end Peanlib.CloudZModUniversalCast
#print axioms Peanlib.CloudZModUniversalCast.castNatCF
#print axioms Peanlib.CloudZModUniversalCast.castOneCF
#print axioms Peanlib.CloudZModUniversalCast.castAddCF
#print axioms Peanlib.CloudZModUniversalCast.castMulCF
#print axioms Peanlib.CloudZModUniversalCast.castNegCF
#print axioms Peanlib.CloudZModUniversalCast.castSubCF
#print axioms Peanlib.CloudZModUniversalCast.castIntCF
