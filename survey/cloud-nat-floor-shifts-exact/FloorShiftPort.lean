import NatFloorTransport
namespace Peanlib.CloudFloorShift
open Peanlib.NatFloorTransport Peanlib.MonotoneGap Peanlib.MonotoneResidual
universe u
set_option linter.unusedSectionVars false
variable {R:Type u} [Semiring R] [ord:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := ord.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := cleanPartial.toPreorder
local instance (priority:=4000) cleanLE : LE R := cleanPre.toLE
local instance (priority:=4000) cleanLT : LT R := cleanPre.toLT
variable [FloorSemiring R] {a:R} [strict:IsStrictOrderedRing R]
local instance (priority:=4000) cleanCancelAdd : IsOrderedCancelAddMonoid R := strict.toIsOrderedCancelAddMonoid
local instance (priority:=4000) cleanOrdAdd : IsOrderedAddMonoid R := cleanCancelAdd.toIsOrderedAddMonoid
private theorem addLE {x y:R} (h:x≤y) (z:R) : x+z≤y+z := IsOrderedAddMonoid.add_le_add_left x y h z
private theorem addLT {x y:R} (h:x<y) (z:R) : x+z<y+z :=
  (lt_iff_le_not_ge).mpr ⟨addLE h.le z,fun he=>not_le_of_gt h (IsOrderedCancelAddMonoid.le_of_add_le_add_right z y x he)⟩
private theorem castNonneg (n:Nat) : 0≤(n:R) := by
  cases n with
  | zero => rw [Nat.cast_zero]
  | succ n =>
    have h:=floorSemiring_natCast_strictMono (R:=R) (Nat.zero_lt_succ n)
    rw [Nat.cast_zero] at h
    exact le_of_lt h
private theorem addNonneg {x y:R} (hx:0≤x) (hy:0≤y) : 0≤x+y := by
  have h:=addLE hx y
  rw [zero_add] at h
  exact le_trans hy h
private theorem castAdd (m n:Nat) : ((m+n:Nat):R)=(m:R)+n := by
  refine natRelLE (fun p q:Prop=>p→q) (fun _ h=>h) (fun h g p=>g (h p))
    (f:=fun k=>((m+k:Nat):R)=(m:R)+k) (a:=0) (fun k _ ih=>?_) (Nat.le_refl 0) (Nat.zero_le n) ?_
  · rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
theorem floorAdd (ha:0≤a) (n:Nat) : Nat.floor (a+(n:R))=Nat.floor a+n := by
  apply (nat_floor_eq_iff (addNonneg ha (castNonneg n))).mpr
  have h := (nat_floor_eq_iff (a:=a) (n:=Nat.floor a) ha).mp rfl
  constructor
  · rw [castAdd]
    exact addLE h.1 _
  · rw [castAdd,add_right_comm]
    exact addLT h.2 _
theorem floorAddOne (ha:0≤a) : Nat.floor (a+1)=Nat.floor a+1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact floorAdd ha 1
theorem floorAddOfNat (ha:0≤a) (n:Nat) [n.AtLeastTwo] : Nat.floor (a+OfNat.ofNat n)=Nat.floor a+OfNat.ofNat n := floorAdd ha n
theorem ceilAdd (ha:0≤a) (n:Nat) : Nat.ceil (a+(n:R))=Nat.ceil a+n := by
  let k:=Nat.ceil (a+(n:R))
  have up : a+(n:R)≤(k:R):=(FloorSemiring.gc_ceil _ _).mp (Nat.le_refl _)
  have hk:n≤k := by
    have hn: (n:R)≤a+(n:R) := by
      have v:=addLE ha (n:R)
      rw [zero_add] at v;exact v
    have hnk:Nat.ceil (n:R)≤k := (FloorSemiring.gc_ceil (n:R) k).mpr (le_trans hn up)
    rw [nat_ceil_natCast] at hnk
    exact hnk
  obtain ⟨d,hd⟩:=natGapLE hk
  apply Nat.le_antisymm
  · apply (FloorSemiring.gc_ceil _ _).mpr
    rw [castAdd]
    exact addLE ((FloorSemiring.gc_ceil a (Nat.ceil a)).mp (Nat.le_refl _)) _
  · have q:a≤(d:R):=by
      apply IsOrderedCancelAddMonoid.le_of_add_le_add_right (n:R) a d
      calc
        a+(n:R)≤(k:R):=up
        _=((n+d:Nat):R):=congrArg (Nat.cast:Nat→R) hd.symm
        _=(n:R)+(d:R):=castAdd n d
        _=(d:R)+(n:R):=add_comm _ _
    have hl:= (FloorSemiring.gc_ceil a d).mpr q
    change Nat.ceil a+n≤k
    rw [←hd,Nat.add_comm n d]
    exact Nat.add_le_add_right hl n
theorem ceilAddOne (ha:0≤a) : Nat.ceil (a+1)=Nat.ceil a+1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact ceilAdd ha 1
theorem ceilAddOfNat (ha:0≤a) (n:Nat) [n.AtLeastTwo] : Nat.ceil (a+OfNat.ofNat n)=Nat.ceil a+OfNat.ofNat n := ceilAdd ha n
theorem ceilAddLe (a b:R) : Nat.ceil (a+b)≤Nat.ceil a+Nat.ceil b := by
  apply (FloorSemiring.gc_ceil _ _).mpr
  rw [castAdd]
  have h1:=addLE ((FloorSemiring.gc_ceil a (Nat.ceil a)).mp (Nat.le_refl _)) b
  have h2:=IsOrderedAddMonoid.add_le_add_right b (Nat.ceil b:R) ((FloorSemiring.gc_ceil b (Nat.ceil b)).mp (Nat.le_refl _)) (Nat.ceil a:R)
  exact le_trans h1 h2
theorem ceilLtAddOne (ha:0≤a) : (Nat.ceil a:R)<a+1 := by
  apply nat_lt_ceil.mp
  rw [ceilAddOne ha]
  exact Nat.lt_succ_self _
section Sub
variable [Sub R] [OrderedSub R] [ExistsAddOfLE R]
private theorem subNonpos {a b:R} (h:a≤b) : a-b≤0 :=
  (OrderedSub.tsub_le_iff_right a b 0).mpr ((zero_add b).symm ▸ h)
private theorem subGap (a:R) (n:Nat) (h:(n:R)≤a) : ∃ c:R,0≤c ∧ a=c+(n:R) ∧ a-(n:R)=c := by
  obtain ⟨c,hc⟩:=ExistsAddOfLE.exists_add_of_le h
  have cn:0≤c := by
    apply IsOrderedCancelAddMonoid.le_of_add_le_add_left (n:R) 0 c
    rw [add_zero,←hc]
    exact h
  have ca : a=c+(n:R) := hc.trans (add_comm _ _)
  have hl:a-(n:R)≤c := (OrderedSub.tsub_le_iff_right a (n:R) c).mpr (le_of_eq ca)
  have hr:c≤a-(n:R) := by
    apply IsOrderedCancelAddMonoid.le_of_add_le_add_right (n:R) c (a-(n:R))
    rw [←ca]
    exact (OrderedSub.tsub_le_iff_right a (n:R) (a-(n:R))).mp (le_refl _)
  exact ⟨c,cn,ca,le_antisymm hl hr⟩
private theorem natSubZero {a b:Nat} (h:a≤b) : a-b=0 := Peanlib.Compare.subZero h
theorem floorSub (a:R) (n:Nat) : Nat.floor (a-(n:R))=Nat.floor a-n := by
  cases le_total a (n:R) with
  | inl h =>
    rw [nat_floor_of_nonpos (subNonpos h),natSubZero (nat_floor_le_of_le h)]
  | inr h =>
    obtain ⟨c,hc,e,f⟩:=subGap a n h
    rw [f,e,floorAdd hc]
    exact Peanlib.Compare.readSub (Nat.add_comm n (Nat.floor c))
theorem floorSubOne (a:R) : Nat.floor (a-1)=Nat.floor a-1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact floorSub a 1
theorem floorSubOfNat (a:R) (n:Nat) [n.AtLeastTwo] : Nat.floor (a-OfNat.ofNat n)=Nat.floor a-OfNat.ofNat n:=floorSub a n
theorem ceilSub (a:R) (n:Nat) : Nat.ceil (a-(n:R))=Nat.ceil a-n := by
  cases le_total a (n:R) with
  | inl h =>
    rw [nat_ceil_eq_zero.mpr (subNonpos h)]
    exact (natSubZero (show Nat.ceil a≤n from (FloorSemiring.gc_ceil a n).mpr h)).symm
  | inr h =>
    obtain ⟨c,hc,e,f⟩:=subGap a n h
    rw [f,e,ceilAdd hc]
    exact Peanlib.Compare.readSub (Nat.add_comm n (Nat.ceil c))
theorem ceilSubOne (a:R) : Nat.ceil (a-1)=Nat.ceil a-1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact ceilSub a 1
theorem ceilSubOfNat (a:R) (n:Nat) [n.AtLeastTwo] : Nat.ceil (a-OfNat.ofNat n)=Nat.ceil a-OfNat.ofNat n := ceilSub a n
end Sub
end Peanlib.CloudFloorShift
#print axioms Peanlib.CloudFloorShift.floorAdd
#print axioms Peanlib.CloudFloorShift.floorAddOne
#print axioms Peanlib.CloudFloorShift.floorAddOfNat
#print axioms Peanlib.CloudFloorShift.ceilAdd
#print axioms Peanlib.CloudFloorShift.ceilAddOne
#print axioms Peanlib.CloudFloorShift.ceilAddOfNat
#print axioms Peanlib.CloudFloorShift.ceilAddLe
#print axioms Peanlib.CloudFloorShift.ceilLtAddOne
#print axioms Peanlib.CloudFloorShift.floorSub
#print axioms Peanlib.CloudFloorShift.floorSubOne
#print axioms Peanlib.CloudFloorShift.floorSubOfNat
#print axioms Peanlib.CloudFloorShift.ceilSub
#print axioms Peanlib.CloudFloorShift.ceilSubOne
#print axioms Peanlib.CloudFloorShift.ceilSubOfNat
