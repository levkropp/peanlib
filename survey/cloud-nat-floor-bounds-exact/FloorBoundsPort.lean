import FloorShiftPort
namespace Peanlib.CloudFloorBounds
open Peanlib.NatFloorTransport Peanlib.MonotoneGap Peanlib.CloudFloorShift
universe u v w
set_option linter.unusedSectionVars false
section Basic
variable {R:Type u} [Semiring R] [ord:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := ord.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := cleanPartial.toPreorder
local instance (priority:=4000) cleanLE : LE R := cleanPre.toLE
local instance (priority:=4000) cleanLT : LT R := cleanPre.toLT
variable [FloorSemiring R] {a:R} {n:Nat} [strict:IsStrictOrderedRing R]
theorem oneLeFloor (x:R) : 1≤Nat.floor x ↔ 1≤x := by
  rw [← (Nat.cast_one (R:=R))]
  exact nat_le_floor_iff' (fun h=>Nat.noConfusion h)
theorem floorPos : 0<Nat.floor a ↔ 1≤a := oneLeFloor a
theorem floorEqZero : Nat.floor a=0 ↔ a<1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact ⟨fun e=>nat_floor_lt' (fun h=>Nat.noConfusion h) |>.mp (e.symm ▸ Nat.zero_lt_succ 0),fun h=>Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((nat_floor_lt' (fun h=>Nat.noConfusion h)).mpr h))⟩
theorem floorEqIff' (hn:n≠0) : Nat.floor a=n ↔ (n:R)≤a ∧ a<(n:R)+1 := by
  rw [← Nat.cast_succ]
  constructor
  · intro e;subst n
    exact ⟨(nat_le_floor_iff' hn).mp (Nat.le_refl _),(nat_floor_lt' (fun h=>Nat.noConfusion h)).mp (Nat.lt_succ_self _)⟩
  · intro h
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((nat_floor_lt' (fun h=>Nat.noConfusion h)).mpr h.2)) ((nat_le_floor_iff' hn).mpr h.1)
end Basic
section Ring
variable {R:Type u} [r:Ring R] [ord:LinearOrder R]
local instance (priority:=4000) cleanPartialR : PartialOrder R := ord.toPartialOrder
local instance (priority:=4000) cleanPreR : Preorder R := cleanPartialR.toPreorder
local instance (priority:=4000) cleanLER : LE R := cleanPreR.toLE
local instance (priority:=4000) cleanLTR : LT R := cleanPreR.toLT
local instance (priority:=4000) cleanMaxR : Max R := ord.toMax
local instance (priority:=4000) cleanNegR : Neg R := r.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubR : Sub R := r.toAddGroup.toSubNegMonoid.toSub
variable [strict:IsStrictOrderedRing R] [FloorSemiring R] {a:R}
local instance (priority:=4000) cleanCancel : IsOrderedCancelAddMonoid R := strict.toIsOrderedCancelAddMonoid
local instance (priority:=4000) cleanOrdAdd : IsOrderedAddMonoid R := cleanCancel.toIsOrderedAddMonoid
private theorem addLE {x y:R} (h:x≤y) (z:R) : x+z≤y+z := IsOrderedAddMonoid.add_le_add_left x y h z
private theorem addLT {x y:R} (h:x<y) (z:R) : x+z<y+z :=
  (lt_iff_le_not_ge).mpr ⟨addLE h.le z,fun he=>not_le_of_gt h (IsOrderedCancelAddMonoid.le_of_add_le_add_right z y x he)⟩
theorem subOneLtFloor (a:R) : a-1<(Nat.floor a:R) := by
  have h := addLT (nat_lt_floor_add_one a) (-1:R)
  rw [←sub_eq_add_neg,add_neg_cancel_right] at h
  exact h
theorem selfSubFloorLtOne (a:R) : a-(Nat.floor a:R)<1 := by
  have h := addLT (nat_lt_floor_add_one a) (-(Nat.floor a:R))
  rw [←sub_eq_add_neg,add_comm (Nat.floor a:R) 1,add_neg_cancel_right] at h
  exact h
theorem zeroLeSelfSubFloor (ha:0≤a) : 0≤a-(Nat.floor a:R) := by
  have h := (nat_floor_eq_iff ha).mp (rfl:Nat.floor a=Nat.floor a)
  have e := addLE h.1 (-(Nat.floor a:R))
  rw [add_neg_cancel,←sub_eq_add_neg] at e
  exact e

def absC (x:R) : R := max x (-x)
private theorem maxBound {x y b:R} (h:x≤b) (j:y≤b) : max x y≤b := by
  cases ord.toDecidableLE x y with
  | isTrue he => rw [ord.max_def,if_pos he];exact j
  | isFalse he => rw [ord.max_def,if_neg he];exact h
private theorem negSub (x y:R) : -(x-y)=y-x := by
  rw [sub_eq_add_neg,neg_add_rev,neg_neg,sub_eq_add_neg]
private theorem subNonpos {x y:R} (h:x≤y) : x-y≤0 := by
  have e:=addLE h (-y)
  rw [←sub_eq_add_neg,add_neg_cancel] at e
  exact e
private theorem floorLower {a:R} (ha:0≤a) : (Nat.floor a:R)≤a := (nat_floor_eq_iff ha).mp (rfl:Nat.floor a=Nat.floor a) |>.1
private theorem ceilUpper (a:R) : a≤(Nat.ceil a:R) := (FloorSemiring.gc_ceil a (Nat.ceil a)).mp (Nat.le_refl _)
private theorem floorRightError (ha:0≤a) : (Nat.floor a:R)-a≤1 := le_trans (subNonpos (floorLower ha)) strict.toZeroLEOneClass.zero_le_one
private theorem ceilLeftError (a:R) : a-(Nat.ceil a:R)≤1 := le_trans (subNonpos (ceilUpper a)) strict.toZeroLEOneClass.zero_le_one
private theorem ceilRightError (ha:0≤a) : (Nat.ceil a:R)-a≤1 := by
  have e:=addLT (ceilLtAddOne ha) (-a)
  rw [←sub_eq_add_neg,add_comm a 1,add_neg_cancel_right] at e
  exact e.le
theorem absSubFloorLe (ha:0≤a) : absC (a-(Nat.floor a:R))≤1 := by
  unfold absC
  apply maxBound (selfSubFloorLtOne a).le
  rw [negSub]
  exact floorRightError ha
theorem absFloorSubLe (ha:0≤a) : absC ((Nat.floor a:R)-a)≤1 := by
  unfold absC
  apply maxBound (floorRightError ha)
  rw [negSub]
  exact (selfSubFloorLtOne a).le
theorem absSubCeilLe (ha:0≤a) : absC (a-(Nat.ceil a:R))≤1 := by
  unfold absC
  apply maxBound (ceilLeftError a)
  rw [negSub]
  exact ceilRightError ha
theorem absCeilSubLe (ha:0≤a) : absC ((Nat.ceil a:R)-a)≤1 := by
  unfold absC
  apply maxBound (ceilRightError ha)
  rw [negSub]
  exact ceilLeftError a
end Ring
end Peanlib.CloudFloorBounds
#print axioms Peanlib.CloudFloorBounds.oneLeFloor
#print axioms Peanlib.CloudFloorBounds.floorPos
#print axioms Peanlib.CloudFloorBounds.floorEqZero
#print axioms Peanlib.CloudFloorBounds.floorEqIff'
#print axioms Peanlib.CloudFloorBounds.subOneLtFloor
#print axioms Peanlib.CloudFloorBounds.selfSubFloorLtOne
#print axioms Peanlib.CloudFloorBounds.zeroLeSelfSubFloor

#print axioms Peanlib.CloudFloorBounds.absSubFloorLe
#print axioms Peanlib.CloudFloorBounds.absFloorSubLe
#print axioms Peanlib.CloudFloorBounds.absSubCeilLe
#print axioms Peanlib.CloudFloorBounds.absCeilSubLe
