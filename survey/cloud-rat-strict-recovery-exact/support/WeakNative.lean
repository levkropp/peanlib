import WeakMulReplay
import CloudProductArithmetic
import CloudAddArithmetic
import NNRatAdditionSupport
import CleanRatAdd
import Mathlib.Data.NNRat.Defs
import Mathlib.Algebra.Order.Ring.Rat
namespace Peanlib.CloudRatWeakRecovery
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge Peanlib.CloudRawFrac
open Peanis.Analysis.Difference
set_option warn.classDefReducibility false
abbrev ac : AddCert := Peanlib.CleanRatAdd.ac
abbrev pc : ProductCert := Peanlib.CleanRatAdd.pc
theorem scaleValue (z:Int) (d:Nat) : value (ipos z*d) (ineg z*d)=Int.mul z (Int.ofNat d) :=
 (scale d (ipos z) (ineg z)).trans (congrArg (fun w=>Int.mul w (Int.ofNat d)) (decode z))
theorem mulComm (a b:Rat) : rmul pc a b=rmul pc b a := by
 apply Peanlib.CleanRatAdd.ratEqCross
 have h := mulRatRaw pc a b
 rw [mulFComm] at h
 exact FTrans h (FSymm (mulRatRaw pc b a))
abbrev MulWitness (a c u:Rat) : Prop :=
 ipos u.num*(a.den*c.den)+(ineg a.num*ipos c.num)*u.den = ineg u.num*(a.den*c.den)+(ipos a.num*ipos c.num)*u.den
theorem mulWitness (a c:Rat) (hc:rle rzero c) : MulWitness a c (rmul pc a c) := by
 let u:=rmul pc a c
 let cn:NNQ:=⟨c,hc⟩
 have hcn : Int.ofNat (ipos c.num)=c.num := (congrArg Int.ofNat (nnPosCoord cn)).trans (nnNumInt cn)
 have hu : value (ipos u.num*(a.den*c.den)) (ineg u.num*(a.den*c.den))=Int.mul (Int.mul u.num (Int.ofNat a.den)) (Int.ofNat c.den) :=
   (scaleValue u.num (a.den*c.den)).trans (intMulAssoc u.num (Int.ofNat a.den) (Int.ofNat c.den)).symm
 have ha := scaleValue a.num (ipos c.num)
 have hv : value ((ipos a.num*ipos c.num)*u.den) ((ineg a.num*ipos c.num)*u.den)=Int.mul (Int.mul a.num c.num) (Int.ofNat u.den) :=
   (scale _ _ _).trans (congrArg (fun z=>Int.mul z (Int.ofNat u.den)) (ha.trans (congrArg (Int.mul a.num) hcn)))
 exact (Peanis.Analysis.Difference.eq _ _ _ _).mp (hu.trans ((productCross pc a c).trans hv.symm))
theorem mulLE (a b c:Rat) (hc:rle rzero c) (hab:rle a b) : rle (rmul pc a c) (rmul pc b c) := by
 let u:=rmul pc a c
 let v:=rmul pc b c
 have h1 : nle (crossLeft a b) (crossRight a b) := (nleIff _ _).mpr ((ratLeCross _ _).mp hab)
 have ha:=mulWitness a c hc
 have hb:=mulWitness b c hc
 have goal:nle (crossLeft u v) (crossRight u v) :=
  fun no=>WeakMulReplay.exportedNegative (fun mono _=>mono (ipos a.num) (ineg a.num) (ipos b.num) (ineg b.num) (ipos c.num)
    (ipos u.num) (ineg u.num) (ipos v.num) (ineg v.num) a.den b.den c.den u.den v.den
    ((nleIff _ _).mpr (denPos a)) ((nleIff _ _).mpr (denPos b)) ((nleIff _ _).mpr (denPos c))
    ((nleIff _ _).mpr (denPos u)) ((nleIff _ _).mpr (denPos v)) h1 ha hb no)
 exact (ratLeCross _ _).mpr ((nleIff _ _).mp goal)
theorem leRefl (a:Rat) : rle a a := (ratLeCross _ _).mpr (by unfold crossLeft crossRight; exact (Nat.add_comm _ _) ▸ Nat.le_refl _)
theorem leTrans (a b c:Rat) (h:rle a b) (j:rle b c) : rle a c := by
 have ha : nle (crossLeft a b) (crossRight a b) := (nleIff _ _).mpr ((ratLeCross _ _).mp h)
 have hb : nle (crossLeft b c) (crossRight b c) := (nleIff _ _).mpr ((ratLeCross _ _).mp j)
 have hc : nle (crossLeft a c) (crossRight a c) :=
  fun no=>WeakMulReplay.exportedNegative (fun _ rest=>rest (fun tr _=>tr (ipos a.num) (ineg a.num) (ipos b.num) (ineg b.num) (ipos c.num) (ineg c.num) a.den b.den c.den ((nleIff _ _).mpr (denPos a)) ((nleIff _ _).mpr (denPos b)) ((nleIff _ _).mpr (denPos c)) ha hb no))
 exact (ratLeCross _ _).mpr ((nleIff _ _).mp hc)
theorem ltIff (a b:Rat) : rlt a b ↔ rle a b ∧ ¬rle b a := by
 have hrev : crossRight a b≤crossLeft a b ↔ rle b a := (Iff.of_eq (congrArg₂ Nat.le (revCross a b).symm (revCross b a))).trans (ratLeCross b a).symm
 exact (ratLtCross a b).trans (Nat.lt_iff_le_and_not_ge.trans (and_congr (ratLeCross a b).symm (not_congr hrev)))
def preorder : Preorder Rat where
 le := rle
 lt := rlt
 le_refl := leRefl
 le_trans := leTrans
 lt_iff_le_not_ge := ltIff
def mulCF : Mul Rat := ⟨rmul pc⟩
def zeroCF : Zero Rat := ⟨rzero⟩
theorem exactPosMulMono : @PosMulMono Rat mulCF zeroCF preorder := by
 apply @PosMulMono.mk Rat mulCF zeroCF preorder
 intro c hc a b hab
 change rle (rmul pc c a) (rmul pc c b)
 rw [mulComm c a,mulComm c b]
 exact mulLE a b c hc hab

def nnAddCommMonoid : AddCommMonoid NNQ where
 add := nnadd ac
 zero := nnzero
 add_comm a b := Subtype.ext (Peanlib.CleanRatAdd.addComm a.val b.val)
 add_assoc a b c := Subtype.ext (Peanlib.CleanRatAdd.addAssoc a.val b.val c.val)
 zero_add a := Subtype.ext (Peanlib.CleanRatAdd.zeroAdd a.val)
 add_zero a := Subtype.ext (Peanlib.CleanRatAdd.addZero a.val)
 nsmul n a := nnmul pc (nnNat n) a
 nsmul_zero a := Subtype.ext (Peanlib.CleanRatAdd.mulZero a.val)
 nsmul_succ n a := Subtype.ext (Peanlib.CleanRatAdd.nsmulSucc n a.val)
def nnAddWithOne : AddMonoidWithOne NNQ where
 __ := nnAddCommMonoid.toAddMonoid
 one := nnone
 natCast := nnNat
 natCast_zero := rfl
 natCast_succ a := Subtype.ext (Peanlib.CleanRatAdd.rnatSucc a)
theorem exactNNCharZero : @CharZero NNQ nnAddWithOne := by
 apply @CharZero.mk NNQ nnAddWithOne
 intro a b h
 change nnNat a=nnNat b at h
 have he:Int.ofNat a=Int.ofNat b:=congrArg (fun q:NNQ=>q.val.num) h
 have e:a+0=0+b := (Peanis.Analysis.Difference.eq a 0 b 0).mp ((pos a).trans (he.trans (pos b).symm))
 exact Decidable.byContradiction (fun no=>WeakMulReplay.exportedNegative (fun _ rest=>rest (fun _ inj=>no (inj a b e))))
#print axioms mulWitness
#print axioms mulLE
#print axioms preorder
#print axioms exactPosMulMono
#print axioms nnAddCommMonoid
#print axioms nnAddWithOne
#print axioms exactNNCharZero
end Peanlib.CloudRatWeakRecovery
