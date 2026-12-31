import MapRecurrencePort
namespace Peanlib.EDSRec
variable {R S:Type*} [CommRing R] [CommRing S] {F:Type*} [FunLike F R S] [RingHomClass F R S]

def preNormIntCF (b c d:R)(n:Int):R := n.sign * preNormCF b c d n.natAbs

private theorem castZ (A:Type*) [CommRing A] : (IntCast.intCast (Int.ofNat 0):A)=0 :=
  (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero
private abbrev cleanNeg {A:Type*} [i:CommRing A] (a:A):A :=
  @Neg.neg A ((Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=i))).toNeg) a
private theorem castM (A:Type*) [CommRing A] : (IntCast.intCast (Int.negSucc 0):A)=cleanNeg (1:A) :=
  (AddGroupWithOne.intCast_negSucc 0).trans (congrArg cleanNeg Nat.cast_one)
private theorem cleanZeroSub {A:Type*} [i:CommRing A] (x:A):0-x=cleanNeg x :=
  add_right_cancel ((sub_add_cancel 0 x).trans
    (@AddGroup.neg_add_cancel A (AddGroupWithOne.toAddGroup (self:=Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=i)))) x).symm)
private theorem mapNegClean (f:F) (x:R) : f (cleanNeg x) = cleanNeg (f x) := by
  have h:=cleanMapSub f 0 x
  rw [cleanZeroSub,map_zero,cleanZeroSub] at h
  exact h
theorem mapSign (f:F) (n:Int) : f (n.sign:R) = (n.sign:S) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change f (IntCast.intCast (Int.ofNat 0):R)=(IntCast.intCast (Int.ofNat 0):S)
      rw [castZ,castZ,map_zero]
    | succ n =>
      change f ((1:Int):R)=((1:Int):S)
      exact (congrArg f (show ((1:Int):R)=1 from Int.cast_one)).trans ((map_one f).trans (show ((1:Int):S)=1 from Int.cast_one).symm)
  | negSucc n =>
    change f (IntCast.intCast (Int.negSucc 0):R)=(IntCast.intCast (Int.negSucc 0):S)
    rw [castM,castM,mapNegClean,map_one]
#print axioms castZ
#print axioms castM
#print axioms mapNegClean
#print axioms cleanZeroSub
#print axioms mapSign
theorem exactMapPreInt (f:F) (b c d:R) (n:Int) :
    f (preNormIntCF b c d n) = preNormIntCF (f b) (f c) (f d) n := by
  unfold preNormIntCF
  rw [map_mul,mapSign,exactMapPre]
#print axioms preNormIntCF
#print axioms exactMapPreInt
end Peanlib.EDSRec
