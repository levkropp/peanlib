import NatFloorTransport
namespace Peanlib.CloudFloorMaps
open Peanlib.NatFloorTransport Peanlib.MonotoneGap Peanlib.MonotoneResidual
universe u v w
set_option linter.unusedSectionVars false
section IntCeil
variable {R:Type u} [r:Ring R] [o:LinearOrder R]
local instance (priority:=4000) cleanPartialR : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPreR : Preorder R := cleanPartialR.toPreorder
local instance (priority:=4000) cleanLER : LE R := cleanPreR.toLE
local instance (priority:=4000) cleanLTR : LT R := cleanPreR.toLT
local instance (priority:=4000) cleanNegR : Neg R := r.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubR : Sub R := r.toAddGroup.toSubNegMonoid.toSub
variable [ord:IsOrderedRing R] [FloorSemiring R]
local instance (priority:=4000) cleanOrd : IsOrderedAddMonoid R := ord.toIsOrderedAddMonoid
private theorem castNonneg (n:Nat) : 0≤(n:R) := by
  cases n with
  | zero=>rw [Nat.cast_zero]
  | succ k=>
    have h:=floorSemiring_natCast_strictMono (R:=R) (Nat.zero_lt_succ k)
    rw [Nat.cast_zero] at h
    exact h.le
theorem ceilIntCast (z:Int) : Nat.ceil (z:R)=z.toNat := by
  cases z with
  | ofNat n =>
    rw [show ((Int.ofNat n:Int):R)=(n:R) from AddGroupWithOne.intCast_ofNat n]
    change Nat.ceil (n:R)=n
    apply Nat.le_antisymm
    · exact (FloorSemiring.gc_ceil _ _).mpr (le_refl _)
    · cases natDiscrete n (Nat.ceil (n:R)) with
      | inl h=>exact h
      | inr h=>
        exfalso
        apply (lt_iff_le_not_ge.mp (floorSemiring_natCast_strictMono (R:=R) h)).2
        exact (FloorSemiring.gc_ceil (n:R) (Nat.ceil (n:R))).mp (Nat.le_refl _)
  | negSucc n =>
    rw [show ((Int.negSucc n:Int):R)=-(n.succ:R) from AddGroupWithOne.intCast_negSucc n]
    change Nat.ceil (-(n.succ:R))=0
    apply nat_ceil_eq_zero.mpr
    have h := IsOrderedAddMonoid.add_le_add_left 0 (n.succ:R) (castNonneg n.succ) (-(n.succ:R))
    rw [zero_add,add_neg_cancel] at h
    exact h
end IntCeil
section Map
variable {R:Type u} [Semiring R] [oR:LinearOrder R]
local instance (priority:=4000) partialR : PartialOrder R := oR.toPartialOrder
local instance (priority:=4000) preR : Preorder R := partialR.toPreorder
local instance (priority:=4000) leR : LE R := preR.toLE
local instance (priority:=4000) ltR : LT R := preR.toLT
variable [FloorSemiring R] {a:R}
variable {S:Type v} [Semiring S] [oS:LinearOrder S]
local instance (priority:=4000) partialS : PartialOrder S := oS.toPartialOrder
local instance (priority:=4000) preS : Preorder S := partialS.toPreorder
local instance (priority:=4000) leS : LE S := preS.toLE
local instance (priority:=4000) ltS : LT S := preS.toLT
variable [FloorSemiring S] {b:S}
section
variable [IsStrictOrderedRing R] [IsStrictOrderedRing S]
theorem floorCongr (h:∀ n:Nat,(n:R)≤a ↔ (n:S)≤b) : Nat.floor a=Nat.floor b := by
  have hz:=h 0
  rw [Nat.cast_zero,Nat.cast_zero] at hz
  cases le_total a 0 with
  | inl ha =>
    cases le_total b 0 with
    | inl hb=>rw [nat_floor_of_nonpos ha,nat_floor_of_nonpos hb]
    | inr hb=>
      have ez: 0≤a:=hz.mpr hb
      have eq:a=0:=le_antisymm ha ez
      have floorA:Nat.floor a=0:=nat_floor_of_nonpos ha
      cases natDiscrete (Nat.floor b) 0 with
      | inl hh=>exact floorA.trans ((Nat.eq_zero_of_le_zero hh).symm)
      | inr hh=>
        have hn:1≤Nat.floor b:=hh
        have h1: (1:Nat)≤Nat.floor a:=nat_le_floor ((h 1).mpr ((FloorSemiring.gc_floor hb).mp hn))
        rw [floorA] at h1
        exact False.elim (Nat.not_succ_le_zero 0 h1)
  | inr ha =>
    have hb:=hz.mp ha
    apply Nat.le_antisymm
    · exact nat_le_floor ((h _).mp ((FloorSemiring.gc_floor ha).mp (Nat.le_refl _)))
    · exact nat_le_floor ((h _).mpr ((FloorSemiring.gc_floor hb).mp (Nat.le_refl _)))
end
variable {F:Type w} [FunLike F R S] [RingHomClass F R S]
private theorem castMap (f:F) (n:Nat) : f (n:R)=(n:S) := by
  refine natRelLE (fun p q:Prop=>p→q) (fun _ h=>h) (fun h g p=>g (h p))
    (f:=fun k=>f (k:R)=(k:S)) (a:=0) (fun k _ ih=>?_) (Nat.le_refl 0) (Nat.zero_le n) ?_
  · rw [Nat.cast_succ,map_add,ih,map_one,Nat.cast_succ]
  · rw [Nat.cast_zero,map_zero,Nat.cast_zero]
private theorem strictLeIff (f:F) (hf:StrictMono f) {x y:R} : f x≤f y↔x≤y := by
  constructor
  · intro h
    cases le_total x y with
    | inl he=>exact he
    | inr he=>
      cases oR.toDecidableLE x y with
      | isTrue p=>exact p
      | isFalse p=>exact False.elim (not_le_of_gt (hf ((lt_iff_le_not_ge).mpr ⟨he,p⟩)) h)
  · intro h
    cases oR.toDecidableLE y x with
    | isTrue p=>exact le_of_eq (congrArg (fun z:R=>f z) (le_antisymm h p))
    | isFalse p=>exact le_of_lt (hf ((lt_iff_le_not_ge).mpr ⟨h,p⟩))
theorem mapFloor [IsStrictOrderedRing R] [IsStrictOrderedRing S] (f:F) (hf:StrictMono f) (a:R) : Nat.floor (f a)=Nat.floor a := by
  apply floorCongr
  intro n
  rw [←castMap f n]
  exact strictLeIff f hf
theorem mapCeil (f:F) (hf:StrictMono f) (a:R) : Nat.ceil (f a)=Nat.ceil a := by
  apply Nat.le_antisymm
  · apply (FloorSemiring.gc_ceil _ _).mpr
    rw [←castMap f]
    exact (strictLeIff f hf).mpr ((FloorSemiring.gc_ceil a (Nat.ceil a)).mp (Nat.le_refl _))
  · apply (FloorSemiring.gc_ceil _ _).mpr
    apply (strictLeIff f hf).mp
    rw [castMap f]
    exact (FloorSemiring.gc_ceil (f a) (Nat.ceil (f a))).mp (Nat.le_refl _)
end Map
end Peanlib.CloudFloorMaps
#print axioms Peanlib.CloudFloorMaps.ceilIntCast
#print axioms Peanlib.CloudFloorMaps.floorCongr
#print axioms Peanlib.CloudFloorMaps.mapFloor
#print axioms Peanlib.CloudFloorMaps.mapCeil
