import CloudOrderReplay
import CloudAddArithmetic
import NNRatAdditionSupport
import CleanRatAdd
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Ring.Rat
namespace Peanlib.CloudRatOrderFoundation
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge
open Peanis.Analysis.Difference
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
abbrev cert : AddCert := Peanlib.CleanRatAdd.ac
def addCF : Add Rat := ⟨radd cert⟩
abbrev AddWitness (a b u:Rat) : Prop :=
 ipos u.num*(a.den*b.den) + (ineg a.num*b.den+ineg b.num*a.den)*u.den =
 ineg u.num*(a.den*b.den) + (ipos a.num*b.den+ipos b.num*a.den)*u.den
theorem scaleValue (z:Int) (d:Nat) : value (ipos z*d) (ineg z*d)=Int.mul z (Int.ofNat d) :=
 (scale d (ipos z) (ineg z)).trans (congrArg (fun w=>Int.mul w (Int.ofNat d)) (decode z))
theorem addWitness (a b:Rat) : AddWitness a b (radd cert a b) := by
 let u:=radd cert a b
 have hu : value (ipos u.num*(a.den*b.den)) (ineg u.num*(a.den*b.den))=Int.mul (Int.mul u.num (Int.ofNat a.den)) (Int.ofNat b.den) :=
  (scaleValue u.num (a.den*b.den)).trans (intMulAssoc u.num (Int.ofNat a.den) (Int.ofNat b.den)).symm
 have ha : value (ipos a.num*b.den) (ineg a.num*b.den)=Int.mul a.num (Int.ofNat b.den) := scaleValue _ _
 have hb : value (ipos b.num*a.den) (ineg b.num*a.den)=Int.mul b.num (Int.ofNat a.den) := scaleValue _ _
 have hv : value (ipos a.num*b.den+ipos b.num*a.den) (ineg a.num*b.den+ineg b.num*a.den)=rawNum a b :=
  (Peanis.Analysis.Difference.add _ _ _ _).trans (congrArg₂ Int.add ha hb)
 have hraw : value ((ipos a.num*b.den+ipos b.num*a.den)*u.den) ((ineg a.num*b.den+ineg b.num*a.den)*u.den)=Int.mul (rawNum a b) (Int.ofNat u.den) :=
  (scale _ _ _).trans (congrArg (fun z=>Int.mul z (Int.ofNat u.den)) hv)
 exact (Peanis.Analysis.Difference.eq _ _ _ _).mp (hu.trans ((addCross cert a b).trans hraw.symm))
theorem addLE (a b c:Rat) (h:rle a b) : rle (radd cert c a) (radd cert c b) := by
 let u:=radd cert c a
 let v:=radd cert c b
 have h1 : nle (crossLeft a b) (crossRight a b) := (nleIff _ _).mpr ((ratLeCross _ _).mp h)
 have ha := addWitness c a
 have hb := addWitness c b
 have goal:nle (crossLeft u v) (crossRight u v) :=
  fun no=>CloudOrderReplay.exportedNegative (fun mono _=> mono (ipos a.num) (ineg a.num) (ipos b.num) (ineg b.num) (ipos c.num) (ineg c.num)
    (ipos u.num) (ineg u.num) (ipos v.num) (ineg v.num) a.den b.den c.den u.den v.den
    ((nleIff _ _).mpr (denPos a)) ((nleIff _ _).mpr (denPos b)) ((nleIff _ _).mpr (denPos c))
    ((nleIff _ _).mpr (denPos u)) ((nleIff _ _).mpr (denPos v)) h1 ha hb no)
 exact (ratLeCross _ _).mpr ((nleIff _ _).mp goal)
theorem leRefl (a:Rat) : rle a a := (ratLeCross _ _).mpr (by unfold crossLeft crossRight; exact (Nat.add_comm _ _) ▸ Nat.le_refl _)
theorem leTrans (a b c:Rat) (h:rle a b) (j:rle b c) : rle a c := by
 have ha : nle (crossLeft a b) (crossRight a b) := (nleIff _ _).mpr ((ratLeCross _ _).mp h)
 have hb : nle (crossLeft b c) (crossRight b c) := (nleIff _ _).mpr ((ratLeCross _ _).mp j)
 have hc : nle (crossLeft a c) (crossRight a c) :=
  fun no=>CloudOrderReplay.exportedNegative (fun _ rest=>rest (fun tr _=>tr (ipos a.num) (ineg a.num) (ipos b.num) (ineg b.num) (ipos c.num) (ineg c.num) a.den b.den c.den ((nleIff _ _).mpr (denPos a)) ((nleIff _ _).mpr (denPos b)) ((nleIff _ _).mpr (denPos c)) ha hb no))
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
theorem exactOrder : @IsOrderedAddMonoid Rat Peanlib.CleanRatAdd.addCommMonoid preorder := by
 letI : AddCommMonoid Rat := Peanlib.CleanRatAdd.addCommMonoid
 letI : Preorder Rat := preorder
 refine {add_le_add_left := ?_,add_le_add_right := ?_}
 · intro a b h c
   change rle (radd cert a c) (radd cert b c)
   rw [Peanlib.CleanRatAdd.addComm a c,Peanlib.CleanRatAdd.addComm b c]
   exact addLE a b c h
 · intro a b h c
   exact addLE a b c h
theorem exactCharZero : @CharZero Rat Peanlib.CleanRatAdd.addWithOne := by
 letI : AddMonoidWithOne Rat := Peanlib.CleanRatAdd.addWithOne
 constructor
 intro a b h
 change rnat a=rnat b at h
 have he:Int.ofNat a=Int.ofNat b:=congrArg Rat.num h
 have e:a+0=0+b := (Peanis.Analysis.Difference.eq a 0 b 0).mp ((pos a).trans (he.trans (pos b).symm))
 exact Decidable.byContradiction (fun no=>CloudOrderReplay.exportedNegative (fun _ rest=>rest (fun _ inj=>no (inj a b e))))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Rat.instIsOrderedAddMonoid | throwError "actual source missing"
 let .ok true:=Kernel.isDefEq env {} raw.type (← getConstInfo `Peanlib.CloudRatOrderFoundation.exactOrder).type | throwError "actual Rat ordered monoid type mismatch"
 IO.println "actual Rat ordered monoid native instance kernel defeq"
#print axioms addWitness
#print axioms addLE
#print axioms leRefl
#print axioms leTrans
#print axioms ltIff
#print axioms preorder
#print axioms exactOrder
#print axioms exactCharZero
end Peanlib.CloudRatOrderFoundation
