import Replay
import CloudAddArithmetic
import NNRatAdditionSupport
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
namespace Peanlib.CloudRatAddMono
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatProductBridge Peanlib.RatAdditionBridge
open Peanis.Analysis.Difference
set_option warn.classDefReducibility false
abbrev cert : AddCert := CloudAddReplay.arithmetic.1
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
  Replay.exportedNegative (ipos a.num) (ineg a.num) (ipos b.num) (ineg b.num) (ipos c.num) (ineg c.num)
    (ipos u.num) (ineg u.num) (ipos v.num) (ineg v.num) a.den b.den c.den u.den v.den
    ((nleIff _ _).mpr (denPos a)) ((nleIff _ _).mpr (denPos b)) ((nleIff _ _).mpr (denPos c))
    ((nleIff _ _).mpr (denPos u)) ((nleIff _ _).mpr (denPos v)) h1 ha hb
 exact (ratLeCross _ _).mpr ((nleIff _ _).mp goal)
theorem exact : @AddLeftMono Rat addCF Rat.instLE where
 elim := by
  intro c a b h
  exact addLE a b c h
#print axioms addWitness
#print axioms addLE
#print axioms exact
end Peanlib.CloudRatAddMono
