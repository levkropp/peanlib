import NNRatSignedCrossSupport
import RatToNNCutSupport
import NNRatAdditionSupport
namespace Peanlib.RatToNNAddLeSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge
open Peanlib.RatAdditionBridge Peanlib.NNRatSignedCrossSupport Peanlib.NNRatLiftSupport Peanlib.RatToNNCutSupport
open Peanis.Analysis.Difference

abbrev AddMonoCert := ∀ ap an ad bp bn bd cp cn cd dp dn dd : Nat,
    ap*cd+cn*ad≤an*cd+cp*ad → bp*dd+dn*bd≤bn*dd+dp*bd →
    (ap*bd+bp*ad)*(cd*dd)+(cn*dd+dn*cd)*(ad*bd)≤
      (an*bd+bn*ad)*(cd*dd)+(cp*dd+dp*cd)*(ad*bd)

def addP (a b : Rat) : Nat := ipos a.num*b.den+ipos b.num*a.den
def addN (a b : Rat) : Nat := ineg a.num*b.den+ineg b.num*a.den

theorem rawNumDecode (a b : Rat) : value (addP a b) (addN a b)=rawNum a b := by
  have ha := (scale b.den (ipos a.num) (ineg a.num)).trans (congrArg (fun z : Int => Int.mul z (Int.ofNat b.den)) (decode a.num))
  have hb := (scale a.den (ipos b.num) (ineg b.num)).trans (congrArg (fun z : Int => Int.mul z (Int.ofNat a.den)) (decode b.num))
  exact (add _ _ _ _).trans (congrArg₂ Int.add ha hb)

theorem rawScaledDecode (a b : Rat) (k : Nat) :
    value (addP a b*k) (addN a b*k)=Int.mul (rawNum a b) (Int.ofNat k) :=
  (scale k (addP a b) (addN a b)).trans (congrArg (fun z : Int => Int.mul z (Int.ofNat k)) (rawNumDecode a b))

theorem addMono (ac : AddCert) (sc : LeCert) (mc : AddMonoCert) (a b c d : Rat)
    (ha : rle a c) (hb : rle b d) : rle (radd ac a b) (radd ac c d) := by
  have e := mc _ _ _ _ _ _ _ _ _ _ _ _ ((ratLeCross a c).mp ha) ((ratLeCross b d).mp hb)
  have he : Int.le (Int.mul (rawNum a b) (Int.ofNat (rawDen c d))) (Int.mul (rawNum c d) (Int.ofNat (rawDen a b))) :=
    Eq.mp (congrArg₂ Int.le (rawScaledDecode a b (rawDen c d)) (rawScaledDecode c d (rawDen a b)))
      ((Peanis.Analysis.Difference.le _ _ _ _).mpr e)
  rw [addFullNorm,addFullNorm]
  exact (normCrossLe sc (rawNum a b) (rawNum c d) (rawDen a b) (rawDen c d)
    (Nat.mul_pos (denPos a) (denPos b)) (Nat.mul_pos (denPos c) (denPos d))).mpr he

theorem leMax (q : Rat) : rle q (nnTo q).val := by
  change rle q (rmax q rzero)
  unfold rmax
  split
  · assumption
  · exact (ratLeCross q q).mpr (Nat.le_of_eq (Nat.add_comm _ _))

theorem addToLe (ac : AddCert) (sc : LeCert) (mc : AddMonoCert) (cc : CutCert) (p q : Rat) :
    nnle (nnTo (radd ac q p)) (nnadd ac (nnTo q) (nnTo p)) := by
  apply (toLe cc (radd ac q p) (nnadd ac (nnTo q) (nnTo p))).mpr
  change rle (radd ac q p) (radd ac (nnTo q).val (nnTo p).val)
  exact addMono ac sc mc q p (nnTo q).val (nnTo p).val (leMax q) (leMax p)
end Peanlib.RatToNNAddLeSupport
#print axioms Peanlib.RatToNNAddLeSupport.rawNumDecode
#print axioms Peanlib.RatToNNAddLeSupport.rawScaledDecode
#print axioms Peanlib.RatToNNAddLeSupport.addMono
#print axioms Peanlib.RatToNNAddLeSupport.leMax
#print axioms Peanlib.RatToNNAddLeSupport.addToLe
