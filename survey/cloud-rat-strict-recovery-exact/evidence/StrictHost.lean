import DomainHost
import WeakNative
import OrderNative
import Mathlib.Algebra.Order.Ring.NNRat
namespace Peanlib.CloudRatStrictRecovery
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge Peanlib.RatSignedNormalizeBridge Peanlib.CloudRawFrac Peanlib.RatPowerSupport
open Peanis.Analysis.Difference
open Peanlib.CloudRatDomainRecovery
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
abbrev ac := Peanlib.CleanRatAdd.ac
abbrev pc := Peanlib.CleanRatAdd.pc
-- no source theorem is invoked in these native coordinate proofs
theorem antisymm (a b:Rat) (h:rle a b) (j:rle b a) : a=b := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have h1:crossLeft a b≤crossRight a b := (ratLeCross _ _).mp h
 have h2:crossRight a b≤crossLeft a b := (revCross a b).symm ▸ ((revCross b a).symm ▸ (ratLeCross _ _).mp j)
 have e:=Nat.le_antisymm h1 h2
 have ev:= (Peanis.Analysis.Difference.eq (ipos a.num*b.den) (ineg a.num*b.den) (ipos b.num*a.den) (ineg b.num*a.den)).mpr e
 exact (Peanlib.CloudRatWeakRecovery.scaleValue a.num b.den).symm.trans (ev.trans (Peanlib.CloudRatWeakRecovery.scaleValue b.num a.den))
def partialOrder : PartialOrder Rat where
 __ := Peanlib.CloudRatWeakRecovery.preorder
 le_antisymm := antisymm
theorem addLE (a b c:Rat) (h:rle a b) : rle (radd ac c a) (radd ac c b) :=
 Peanlib.CloudRatOrderFoundation.addLE a b c h
theorem intNegAddCF (a:Int) : Int.add (Int.neg a) a=0 := by
 cases a with
 | ofNat n =>
   cases n with
   | zero => rfl
   | succ n =>
     change Int.subNatNat (n+1) (n+1)=0
     unfold Int.subNatNat
     simp only [Nat.sub_self] <;> rfl
 | negSucc n =>
   change Int.subNatNat (n+1) (n+1)=0
   unfold Int.subNatNat
   simp only [Nat.sub_self] <;> rfl
theorem negAdd (a:Rat) : radd ac (rneg a) a=rzero := by
 apply Peanlib.CleanRatAdd.ratEqCross
 apply FTrans (addRatRaw ac (rneg a) a)
 change Int.mul (Int.add (Int.mul (Int.neg a.num) (Int.ofNat a.den)) (Int.mul a.num (Int.ofNat a.den))) 1=Int.mul 0 (Int.ofNat (a.den*a.den))
 rw [intNegMul]
 have hz : Int.add (Int.neg (Int.mul a.num (Int.ofNat a.den))) (Int.mul a.num (Int.ofNat a.den))=0 := intNegAddCF _
 rw [hz,intMulOne,rZeroMul]
theorem addCancel (a b c:Rat) (h:rle (radd ac c a) (radd ac c b)) : rle a b := by
 have e:=addLE _ _ (rneg c) h
 rw [←Peanlib.CleanRatAdd.addAssoc,←Peanlib.CleanRatAdd.addAssoc,negAdd,Peanlib.CleanRatAdd.zeroAdd,Peanlib.CleanRatAdd.zeroAdd] at e
 exact e
theorem mulLT (a b c:Rat) (hc:rlt rzero c) (h:rlt a b) : rlt (rmul pc c a) (rmul pc c b) := by
 have hcc: rle rzero c := ((Peanlib.CloudRatWeakRecovery.ltIff _ _).mp hc).1
 have hab: rle a b := ((Peanlib.CloudRatWeakRecovery.ltIff _ _).mp h).1
 have h1 := Peanlib.CloudRatWeakRecovery.mulLE a b c hcc hab
 rw [Peanlib.CloudRatWeakRecovery.mulComm a c,Peanlib.CloudRatWeakRecovery.mulComm b c] at h1
 apply (Peanlib.CloudRatWeakRecovery.ltIff _ _).mpr
 refine ⟨h1,?_⟩
 intro hr
 have eq:=antisymm _ _ h1 hr
 have hn:c≠rzero := fun e=>((Peanlib.CloudRatWeakRecovery.ltIff _ _).mp hc).2 (e ▸ Peanlib.CloudRatWeakRecovery.leRefl rzero)
 have e:=mulCancelR a b c hn eq
 exact ((Peanlib.CloudRatWeakRecovery.ltIff _ _).mp h).2 (e ▸ Peanlib.CloudRatWeakRecovery.leRefl b)
theorem exactRatStrict : @IsStrictOrderedRing Rat Peanlib.CloudRatDomainRecovery.semiring partialOrder := by
 letI : Semiring Rat := Peanlib.CloudRatDomainRecovery.semiring
 letI : PartialOrder Rat := partialOrder
 refine {add_le_add_left := ?_, add_le_add_right := ?_, le_of_add_le_add_left := ?_,le_of_add_le_add_right := ?_, zero_le_one := ?_, exists_pair_ne := ?_,mul_lt_mul_of_pos_left := ?_,mul_lt_mul_of_pos_right := ?_}
 · intro a b h c
   change rle (radd ac a c) (radd ac b c)
   rw [Peanlib.CleanRatAdd.addComm a c,Peanlib.CleanRatAdd.addComm b c]
   exact addLE a b c h
 · intro a b h c
   exact addLE a b c h
 · intro c a b h
   exact addCancel a b c h
 · intro c a b h
   change rle (radd ac a c) (radd ac b c) at h
   rw [Peanlib.CleanRatAdd.addComm a c,Peanlib.CleanRatAdd.addComm b c] at h
   exact addCancel a b c h
 · exact rfl
 · exact ⟨rzero,rone,fun h=>Nat.noConfusion (congrArg (fun q:Rat=>q.num.natAbs) h)⟩
 · intro c hc a b h
   exact mulLT a b c hc h
 · intro c hc a b h
   change rlt (rmul pc a c) (rmul pc b c)
   rw [mulComm a c,mulComm b c]
   exact mulLT a b c hc h
def nnSemiring : Semiring NNQ where
 __ := Peanlib.CloudRatWeakRecovery.nnAddCommMonoid
 mul := nnmul pc
 one := nnone
 mul_assoc a b c := Subtype.ext (mulAssocR a.val b.val c.val)
 one_mul a := Subtype.ext (Peanlib.CleanRatAdd.mulOne a.val)
 mul_one a := Subtype.ext ((mulComm a.val rone).trans (Peanlib.CleanRatAdd.mulOne a.val))
 zero_mul a := Subtype.ext (Peanlib.CleanRatAdd.mulZero a.val)
 mul_zero a := Subtype.ext ((mulComm a.val rzero).trans (Peanlib.CleanRatAdd.mulZero a.val))
 left_distrib a b c := Subtype.ext (mulDistrib a.val b.val c.val)
 right_distrib a b c := Subtype.ext ((mulComm (radd ac a.val b.val) c.val).trans ((mulDistrib c.val a.val b.val).trans (congrArg₂ (radd ac) (mulComm c.val a.val) (mulComm c.val b.val))))
 npow n a := nnPow wc a n
 npow_zero a := Subtype.ext (powZero a.val)
 npow_succ n a := Subtype.ext (powSucc n a.val)
 natCast := nnNat
 natCast_zero := rfl
 natCast_succ a := Subtype.ext (Peanlib.CleanRatAdd.rnatSucc a)
def nnPartialOrder : PartialOrder NNQ where
 le a b := rle a.val b.val
 lt a b := rlt a.val b.val
 le_refl a := Peanlib.CloudRatWeakRecovery.leRefl a.val
 le_trans a b c := Peanlib.CloudRatWeakRecovery.leTrans a.val b.val c.val
 lt_iff_le_not_ge a b := Peanlib.CloudRatWeakRecovery.ltIff a.val b.val
 le_antisymm a b h j := Subtype.ext (antisymm a.val b.val h j)
theorem exactNNRatStrict : @IsStrictOrderedRing NNQ nnSemiring nnPartialOrder := by
 letI : Semiring NNQ := nnSemiring
 letI : PartialOrder NNQ := nnPartialOrder
 refine {add_le_add_left := ?_,add_le_add_right := ?_, le_of_add_le_add_left := ?_,le_of_add_le_add_right := ?_, zero_le_one := ?_, exists_pair_ne := ?_,mul_lt_mul_of_pos_left := ?_,mul_lt_mul_of_pos_right := ?_}
 · intro a b h c
   change rle (radd ac a.val c.val) (radd ac b.val c.val)
   rw [Peanlib.CleanRatAdd.addComm a.val c.val,Peanlib.CleanRatAdd.addComm b.val c.val]
   exact addLE a.val b.val c.val h
 · intro a b h c
   exact addLE a.val b.val c.val h
 · intro c a b h
   exact addCancel a.val b.val c.val h
 · intro c a b h
   change rle (radd ac a.val c.val) (radd ac b.val c.val) at h
   rw [Peanlib.CleanRatAdd.addComm a.val c.val,Peanlib.CleanRatAdd.addComm b.val c.val] at h
   exact addCancel a.val b.val c.val h
 · exact rfl
 · exact ⟨nnzero,nnone,fun h=>Nat.noConfusion (congrArg (fun q:NNQ=>q.val.num.natAbs) h)⟩
 · intro c hc a b h
   exact mulLT a.val b.val c.val hc h
 · intro c hc a b h
   change rlt (rmul pc a.val c.val) (rmul pc b.val c.val)
   rw [mulComm a.val c.val,mulComm b.val c.val]
   exact mulLT a.val b.val c.val hc h
#print axioms antisymm
#print axioms partialOrder
#print axioms negAdd
#print axioms addCancel
#print axioms mulLT
#print axioms exactRatStrict
#print axioms nnSemiring
#print axioms nnPartialOrder
#print axioms exactNNRatStrict
end Peanlib.CloudRatStrictRecovery
