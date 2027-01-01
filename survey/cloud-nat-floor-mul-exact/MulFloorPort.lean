import NatFloorTransport
namespace Peanlib.CloudFloorMul
open Peanlib.NatFloorTransport Peanlib.MonotoneGap
universe u
set_option linter.unusedSectionVars false
-- Reuse the constructive fuel decomposition from cloud-finite-product-enumeration-exact.
theorem addSub {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (Peanlib.Compare.readSub e)).symm.trans e
theorem splitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) :
    m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]
      exact Nat.zero_add _
theorem splitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _
theorem remSmall {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem splitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (splitCore hm n)


private theorem quotientInterval {m d k:Nat} (hp:0<d) (lo:k*d≤m) (hi:m<(k+1)*d) : m/d=k := by
  have eq:=splitNat hp m
  have rem:=Nat.mod_lt m hp
  let q:=m/d
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hh:k+1≤q:=h
    have ll:(k+1)*d≤m := by
      calc
        (k+1)*d = d*(k+1) := Nat.mul_comm _ _
        _≤d*q := Nat.mul_le_mul_left d hh
        _≤d*q+m%d := Nat.le_add_right _ _
        _=m := eq
    exact Nat.not_le_of_lt hi ll
  · apply Nat.le_of_not_gt
    intro h
    have ll:m<k*d := by
      calc
        m = d*q+m%d := eq.symm
        _<d*q+d := Nat.add_lt_add_left rem _
        _=d*(q+1) := (Nat.mul_succ _ _).symm
        _≤d*k := Nat.mul_le_mul_left d h
        _=k*d := Nat.mul_comm _ _
    exact Nat.not_le_of_lt ll lo
variable {R:Type u} [Semiring R] [ord:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := ord.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := cleanPartial.toPreorder
local instance (priority:=4000) cleanLE : LE R := cleanPre.toLE
local instance (priority:=4000) cleanLT : LT R := cleanPre.toLT
variable [FloorSemiring R] [strict:IsStrictOrderedRing R]
local instance (priority:=4000) cleanCancelAdd : IsOrderedCancelAddMonoid R := strict.toIsOrderedCancelAddMonoid
local instance (priority:=4000) cleanOrdAdd : IsOrderedAddMonoid R := cleanCancelAdd.toIsOrderedAddMonoid
local instance (priority:=4000) cleanMulPos : MulPosStrictMono R := strict.toMulPosStrictMono
local instance (priority:=4000) cleanPosMul : PosMulStrictMono R := strict.toPosMulStrictMono
private theorem castAdd (m n:Nat) : ((m+n:Nat):R)=(m:R)+n := by
  refine natRelLE (fun p q:Prop=>p→q) (fun _ h=>h) (fun h g p=>g (h p))
    (f:=fun k=>((m+k:Nat):R)=(m:R)+k) (a:=0) (fun k _ ih=>?_) (Nat.le_refl 0) (Nat.zero_le n) ?_
  · rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
private theorem castMul (m n:Nat) : ((m*n:Nat):R)=(m:R)*n := by
  refine natRelLE (fun p q:Prop=>p→q) (fun _ h=>h) (fun h g p=>g (h p))
    (f:=fun k=>((m*k:Nat):R)=(m:R)*k) (a:=0) (fun k _ ih=>?_) (Nat.le_refl 0) (Nat.zero_le n) ?_
  · rw [Nat.mul_succ,castAdd,ih,Nat.cast_succ,mul_add,mul_one]
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
private theorem castComm (n:Nat) (a:R) : (n:R)*a=a*n := by
  refine natRelLE (fun p q:Prop=>p→q) (fun _ h=>h) (fun h g p=>g (h p))
    (f:=fun k=>(k:R)*a=a*k) (a:=0) (fun k _ ih=>?_) (Nat.le_refl 0) (Nat.zero_le n) ?_
  · rw [Nat.cast_succ,add_mul,mul_add,ih,one_mul,mul_one]
  · rw [Nat.cast_zero,zero_mul,mul_zero]
private theorem mulLE {a b c:R} (hc:0<c) (h:a≤b) : a*c≤b*c := by
  cases ord.toDecidableLE b a with
  | isTrue h2 => exact le_of_eq (congrArg (fun x:R=>x*c) (le_antisymm h h2))
  | isFalse h2 => exact le_of_lt (MulPosStrictMono.mul_lt_mul_of_pos_right hc ((lt_iff_le_not_ge).mpr ⟨h,h2⟩))
theorem mulFloorCancel {n:Nat} (hn:n≠0) (a:R) : Nat.floor (a*(n:R))/n=Nat.floor a := by
  have hp:0<n:=Nat.pos_of_ne_zero hn
  have rp:=floorSemiring_natCast_strictMono (R:=R) hp
  rw [Nat.cast_zero] at rp
  cases le_total a 0 with
  | inl h =>
    have hh:=mulLE rp h
    rw [zero_mul] at hh
    rw [nat_floor_of_nonpos hh,nat_floor_of_nonpos h]
    exact quotientInterval hp (Nat.le_of_eq (Nat.zero_mul n)) (by rw [Nat.zero_add,Nat.one_mul];exact hp)
  | inr h =>
    have ha:=mulLE rp h
    rw [zero_mul] at ha
    have floorB: (Nat.floor a:R)≤a ∧ a<(Nat.floor a:R)+1 := (nat_floor_eq_iff h).mp rfl
    apply quotientInterval hp
    · apply (FloorSemiring.gc_floor ha).mpr
      rw [castMul]
      exact mulLE rp floorB.1
    · apply (nat_floor_lt ha).mpr
      rw [castMul,Nat.cast_succ]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right rp floorB.2
theorem castMulFloorCancel {n:Nat} (hn:n≠0) (a:R) : Nat.floor ((n:R)*a)/n=Nat.floor a := by
  rw [castComm]
  exact mulFloorCancel hn a
end Peanlib.CloudFloorMul
#print axioms Peanlib.CloudFloorMul.mulFloorCancel
#print axioms Peanlib.CloudFloorMul.castMulFloorCancel
