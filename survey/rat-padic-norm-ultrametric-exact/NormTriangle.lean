import NormSub
namespace Peanlib.PadicNormAdd
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact Peanlib.PadicNormProduct
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem addPos {a b:Rat} (ha:Pos a) (hb:Pos b):Pos (add a b) := by
  rw [addSame,Peanlib.RatAdditionBridge.addFullNorm]
  unfold Peanlib.RatAdditionBridge.rawNum
  rw [ha,hb]
  unfold Peanlib.RatSignedNormalizeBridge.normSigned
  split <;> first | rfl | (split <;> rfl)

theorem addCrossNat {a b:Rat} (ha:Pos a) (hb:Pos b): (add a b).num.natAbs*(a.den*b.den)=(a.num.natAbs*b.den+b.num.natAbs*a.den)*(add a b).den := by
  have h:=congrArg Int.natAbs (Peanlib.RatAdditionBridge.addCross addCertCF a b)
  rw [←addSame] at h
  unfold Peanlib.RatAdditionBridge.rawNum at h
  rw [ha,hb] at h
  have el : (Int.mul (Int.mul (add a b).num (Int.ofNat a.den)) (Int.ofNat b.den)).natAbs=(add a b).num.natAbs*a.den*b.den := (absMul _ _).trans (congrArg (·*b.den) (absMul _ _))
  rw [el] at h
  change (add a b).num.natAbs*a.den*b.den=(a.num.natAbs*b.den+b.num.natAbs*a.den)*(add a b).den at h
  exact (Peanlib.Compare.mulAssoc _ _ _).symm.trans h

theorem leAddLeft {a b:Rat} (ha:Pos a) (hb:Pos b):rle a (add a b) := by
  apply (posLe ha (addPos ha hb)).mpr
  apply mulLeCancelCF (Nat.pos_of_ne_zero b.den_nz)
  calc
    b.den*(a.num.natAbs*(add a b).den)=(a.num.natAbs*b.den)*(add a b).den := (Peanlib.Compare.mulAssoc _ _ _).symm.trans (congrArg (·*(add a b).den) (Nat.mul_comm _ _))
    _ ≤ (a.num.natAbs*b.den+b.num.natAbs*a.den)*(add a b).den := by
      rw [Nat.mul_comm (a.num.natAbs*b.den),Nat.mul_comm (a.num.natAbs*b.den+b.num.natAbs*a.den)]
      exact mulLeCF _ (Nat.le_add_right _ _)
    _ = (add a b).num.natAbs*(a.den*b.den) := (addCrossNat ha hb).symm
    _ = b.den*((add a b).num.natAbs*a.den) := (Peanlib.Compare.mulAssoc _ _ _).symm.trans (Nat.mul_comm _ _)

theorem leAddRight {a b:Rat} (ha:Pos a) (hb:Pos b):rle b (add a b) := by
  rw [show add a b=add b a from NormAddPA.RatValuation.addCommRep a b]
  exact leAddLeft hb ha

theorem maxLeAdd {a b:Rat} (ha:Pos a) (hb:Pos b):rle (maxR a b) (add a b) := by
  unfold maxR;split
  · exact leAddRight ha hb
  · exact leAddLeft ha hb

theorem exactTriangle : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] (q r:Rat),rle (norm p (add q r)) (add (norm p q) (norm p r)) := by
  intro p hp q r
  have hq:=normPos hp.out q
  have hr:=normPos hp.out r
  exact posTrans (normPos hp.out _) (maxPos hq hr) (addPos hq hr) exactNonarch (maxLeAdd hq hr)
#print axioms addPos
#print axioms addCrossNat
#print axioms exactTriangle
end Peanlib.PadicNormAdd

