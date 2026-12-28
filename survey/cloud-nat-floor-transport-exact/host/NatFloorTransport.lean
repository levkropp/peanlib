-- Native PA-backed floor and ceiling finite discrete transport.
import MonotoneGap
import MonotoneResidual
import Mathlib.Algebra.Order.Floor.Semiring
namespace Peanlib.NatFloorTransport
universe u
open Peanlib.MonotoneGap Peanlib.MonotoneResidual
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- All carrier operations, order laws and floor adjunctions are supplied by
-- the complete original Mathlib hypotheses. PA supplies finite Nat witnesses.
section Partial
variable {R:Type u} [Semiring R] [PartialOrder R] [FloorSemiring R]
private theorem castMonoCF : Monotone (Nat.cast : Nat→R) := by
  intro a b h
  obtain ⟨k,e⟩:=natGapLE h
  have hc : Nat.ceil (a:R)≤a := (FloorSemiring.gc_ceil (a:R) a).mpr (le_refl _)
  have hk : Nat.ceil (a:R)≤a+k:=Nat.le_trans hc (Nat.le_add_right _ _)
  exact (FloorSemiring.gc_ceil (a:R) b).mp (e ▸ hk)

private theorem castNonnegCF (n:Nat) : 0≤(n:R) := by
  have h:=castMonoCF (R:=R) (Nat.zero_le n)
  rw [Nat.cast_zero] at h
  exact h

private theorem castStepStrict (n:Nat) : (n:R)<(n+1:Nat) := by
  have h := castMonoCF (R:=R) (Nat.le_succ n)
  apply lt_of_le_of_ne h
  intro e
  have collapse : ∀ k:Nat, ((n+k:Nat):R)=(n:R) := by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Nat.add_succ,Nat.cast_succ,ih]
      have en:=e.symm
      rw [Nat.cast_succ] at en
      exact en
  let z:=Nat.floor (n:R)
  have hz : n+(z+1)≤z :=
    (FloorSemiring.gc_floor (castNonnegCF (R:=R) n)).mpr (le_of_eq (collapse (z+1)))
  exact Nat.not_succ_le_self z (Nat.le_trans (Nat.le_add_left (z+1) n) hz)

theorem floorSemiring_natCast_strictMono : StrictMono (Nat.cast : Nat→R) :=
  Peanlib.MonotoneGap.strictMono_nat_of_lt_succ (fun n=>castStepStrict (R:=R) n)

private theorem castLeCF {a b:Nat} : (a:R)≤b ↔ a≤b := by
  constructor
  · intro h
    cases natDiscrete a b with
    | inl h=>exact h
    | inr hn=>
      have hlt:b<a:=hn
      exact False.elim ((lt_iff_le_not_ge.mp (floorSemiring_natCast_strictMono (R:=R) hlt)).2 h)
  · intro h; exact castMonoCF (R:=R) h

private theorem castLtCF {a b:Nat} : (a:R)<b ↔ a<b := by
  constructor
  · intro h
    cases natDiscrete b a with
    | inl hba=>exact False.elim ((lt_iff_le_not_ge.mp h).2 (castMonoCF hba))
    | inr hlt=>exact hlt
  · intro h; exact floorSemiring_natCast_strictMono (R:=R) h

private theorem floorLowerCF {a:R}(ha:0≤a) : (Nat.floor a:R)≤a :=
  (FloorSemiring.gc_floor ha).mp (Nat.le_refl _)

private theorem ceilUpperCF (a:R) : a≤(Nat.ceil a:R) :=
  (FloorSemiring.gc_ceil a (Nat.ceil a)).mp (Nat.le_refl _)

theorem nat_le_floor {a:R}{n:Nat}(h:(n:R)≤a) : n≤Nat.floor a :=
  (FloorSemiring.gc_floor (le_trans (castNonnegCF n) h)).mpr h

private theorem floorCastCF (n:Nat) : Nat.floor (n:R)=n := by
  apply Nat.le_antisymm
  · exact castLeCF.mp (floorLowerCF (castNonnegCF n))
  · exact nat_le_floor (le_refl _)

private theorem ceilCastCF (n:Nat) : Nat.ceil (n:R)=n := by
  apply Nat.le_antisymm
  · exact (FloorSemiring.gc_ceil (n:R) n).mpr (le_refl _)
  · exact castLeCF.mp (ceilUpperCF (n:R))
end Partial

section Linear
-- Explicit direct projections of the same supplied original LinearOrder.
variable {R:Type u} [Semiring R] [ord:LinearOrder R]
local instance (priority := 2000) cleanPartial : PartialOrder R := ord.toPartialOrder
local instance (priority := 2000) cleanPre : Preorder R := ord.toPartialOrder.toPreorder
local instance (priority := 2000) cleanLE : LE R := ord.toPartialOrder.toPreorder.toLE
local instance (priority := 2000) cleanLT : LT R := ord.toPartialOrder.toPreorder.toLT
variable [FloorSemiring R] {a b:R}{n:Nat}

private theorem ltOfNotGE {x y:R}(h:¬y≤x) : x<y :=
  (lt_iff_le_not_ge).mpr ⟨(le_total x y).elim id (fun h' => False.elim (h h')),h⟩

theorem nat_floor_lt (ha:0≤a) : Nat.floor a<n ↔ a<(n:R) := by
  constructor
  · intro h
    apply ltOfNotGE
    intro hn
    exact Nat.not_le_of_lt h ((FloorSemiring.gc_floor ha).mpr hn)
  · intro h
    cases natDiscrete n (Nat.floor a) with
    | inl hn=>exact False.elim ((lt_iff_le_not_ge.mp h).2 ((FloorSemiring.gc_floor ha).mp hn))
    | inr hlt=>exact hlt

theorem nat_floor_lt_one (ha:0≤a) : Nat.floor a<1 ↔ a<1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact nat_floor_lt ha

theorem nat_floor_eq_iff (ha:0≤a) : Nat.floor a=n ↔ (n:R)≤a ∧ a<(n:R)+1 := by
  rw [← Nat.cast_succ]
  constructor
  · intro h
    subst n
    exact ⟨floorLowerCF ha,(nat_floor_lt ha).mp (Nat.lt_succ_self _)⟩
  · intro h
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((nat_floor_lt ha).mpr h.2)
    · exact (FloorSemiring.gc_floor ha).mpr h.1

theorem nat_lt_of_floor_lt (h:Nat.floor a<n) : a<(n:R) :=
  ltOfNotGE (fun hn=>Nat.not_le_of_lt h (nat_le_floor hn))

theorem nat_lt_one_of_floor_lt_one (h:Nat.floor a<1) : a<1 := by
  rw [← (Nat.cast_one (R:=R))]
  exact nat_lt_of_floor_lt h

theorem nat_lt_succ_floor (a:R) : a<(Nat.floor a).succ :=
  nat_lt_of_floor_lt (Nat.lt_succ_self _)

theorem nat_lt_floor_add_one (a:R) : a<(Nat.floor a:R)+1 := by
  rw [← Nat.cast_succ]
  exact nat_lt_succ_floor a

theorem nat_lt_ceil : n<Nat.ceil a ↔ (n:R)<a := by
  constructor
  · intro h
    apply ltOfNotGE
    intro h'
    exact Nat.not_le_of_lt h ((FloorSemiring.gc_ceil a n).mpr h')
  · intro h
    cases natDiscrete (Nat.ceil a) n with
    | inl hle=>exact False.elim ((lt_iff_le_not_ge.mp h).2 ((FloorSemiring.gc_ceil a n).mp hle))
    | inr hlt=>exact hlt

theorem nat_ceil_pos : 0<Nat.ceil a ↔ 0<a := by
  rw [← (Nat.cast_zero (R:=R))]
  exact nat_lt_ceil

theorem nat_add_one_le_ceil_iff : n+1≤Nat.ceil a ↔ (n:R)<a :=
  nat_lt_ceil

theorem nat_one_le_ceil_iff : 1≤Nat.ceil a ↔ 0<a :=
  nat_ceil_pos

theorem nat_ceil_eq_zero : Nat.ceil a=0 ↔ a≤0 := by
  rw [← (Nat.cast_zero (R:=R))]
  exact ⟨fun e => (FloorSemiring.gc_ceil a 0).mp (Nat.le_of_eq e),
    fun h=>by
      obtain ⟨k,e⟩:=natGapLE ((FloorSemiring.gc_ceil a 0).mpr h)
      exact Nat.eq_zero_of_le_zero (e ▸ Nat.le_add_right (Nat.ceil a) k)⟩

theorem nat_ceil_eq_iff (hn:n≠0) : Nat.ceil a=n ↔ ((n-1:Nat):R)<a ∧ a≤(n:R) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    change Nat.ceil a=n.succ ↔ (n:R)<a ∧ a≤(n.succ:R)
    exact ⟨fun e=>⟨nat_lt_ceil.mp (e.symm ▸ Nat.lt_succ_self n),
      (FloorSemiring.gc_ceil a n.succ).mp (Nat.le_of_eq e)⟩,
      fun h=>Nat.le_antisymm ((FloorSemiring.gc_ceil a n.succ).mpr h.2) (nat_lt_ceil.mpr h.1)⟩

theorem nat_ceil_le_floor_add_one (a:R) : Nat.ceil a≤Nat.floor a+1 :=
  (FloorSemiring.gc_ceil a (Nat.floor a+1)).mpr (le_of_lt (nat_lt_succ_floor a))

section Strict
variable [IsStrictOrderedRing R]

theorem nat_floor_natCast (n:Nat) : Nat.floor (n:R)=n := floorCastCF n
theorem nat_floor_zero : Nat.floor (0:R)=0 := by rw [← (Nat.cast_zero (R:=R))]; exact floorCastCF 0
theorem nat_floor_one : Nat.floor (1:R)=1 := by rw [← (Nat.cast_one (R:=R))]; exact floorCastCF 1
theorem nat_floor_ofNat (n:Nat) [n.AtLeastTwo] : Nat.floor (OfNat.ofNat n:R)=n := floorCastCF n

theorem nat_floor_of_nonpos (ha:a≤0) : Nat.floor a=0 := by
  by_cases e:a=0
  · cases e;exact nat_floor_zero
  · exact FloorSemiring.floor_of_neg (lt_of_le_of_ne ha e)

theorem nat_floor_mono : Monotone (Nat.floor : R→Nat) := by
  intro a b hab
  cases le_total a 0 with
  | inl h=>rw [nat_floor_of_nonpos h];exact Nat.zero_le _
  | inr h=>exact nat_le_floor (le_trans (floorLowerCF h) hab)

theorem nat_floor_le_floor (hab:a≤b) : Nat.floor a≤Nat.floor b := nat_floor_mono hab

theorem nat_le_floor_iff' (hn:n≠0) : n≤Nat.floor a ↔ (n:R)≤a := by
  constructor
  · intro h
    cases le_total a 0 with
    | inl h0 =>
      rw [nat_floor_of_nonpos h0] at h
      exact False.elim (hn (Nat.eq_zero_of_le_zero h))
    | inr ha=>exact (FloorSemiring.gc_floor ha).mp h
  · exact nat_le_floor

theorem nat_floor_lt' (hn:n≠0) : Nat.floor a<n ↔ a<(n:R) := by
  constructor
  · exact nat_lt_of_floor_lt
  · intro h
    cases natDiscrete n (Nat.floor a) with
    | inl hle=>exact False.elim ((lt_iff_le_not_ge.mp h).2 ((nat_le_floor_iff' hn).mp hle))
    | inr hlt=>exact hlt

theorem nat_pos_of_floor_pos (h:0<Nat.floor a) : 0<a := by
  apply ltOfNotGE
  intro h0
  rw [nat_floor_of_nonpos h0] at h
  exact Nat.not_lt_zero _ h

theorem nat_lt_of_lt_floor (h:n<Nat.floor a) : (n:R)<a :=
  lt_of_lt_of_le (castLtCF.mpr h) (floorLowerCF (le_of_lt (nat_pos_of_floor_pos (Nat.lt_of_le_of_lt (Nat.zero_le n) h))))

theorem nat_floor_le_of_le (h:a≤(n:R)) : Nat.floor a≤n := by
  cases natDiscrete (Nat.floor a) n with
  | inl hle=>exact hle
  | inr hlt=>exact False.elim ((lt_iff_le_not_ge.mp (nat_lt_of_lt_floor hlt)).2 h)

theorem nat_floor_le_one_of_le_one (h:a≤1) : Nat.floor a≤1 := by
  rw [← (Nat.cast_one (R:=R))] at h
  exact nat_floor_le_of_le h

theorem nat_floor_eq_on_Ico (n:Nat) :
    ∀ a∈(Set.Ico (n:R) ((n:R)+1)), Nat.floor a=n :=
  fun a ⟨h0,h1⟩ => (nat_floor_eq_iff (le_trans (castNonnegCF n) h0)).mpr ⟨h0,h1⟩

theorem nat_floor_eq_on_Ico' (n:Nat) :
    ∀ a∈(Set.Ico (n:R) ((n:R)+1)), (Nat.floor a:R)=(n:R) :=
  fun a h=>congrArg (Nat.cast : Nat→R) (nat_floor_eq_on_Ico n a h)

theorem nat_ceil_natCast (n:Nat) : Nat.ceil (n:R)=n := ceilCastCF n
theorem nat_ceil_zero : Nat.ceil (0:R)=0 := by rw [← (Nat.cast_zero (R:=R))]; exact ceilCastCF 0
theorem nat_ceil_one : Nat.ceil (1:R)=1 := by rw [← (Nat.cast_one (R:=R))]; exact ceilCastCF 1
theorem nat_ceil_ofNat (n:Nat) [n.AtLeastTwo] : Nat.ceil (OfNat.ofNat n:R)=n := ceilCastCF n

theorem nat_lt_of_ceil_lt (h:Nat.ceil a<n) : a<(n:R) :=
  lt_of_le_of_lt (ceilUpperCF a) (castLtCF.mpr h)

theorem nat_le_of_ceil_le (h:Nat.ceil a≤n) : a≤(n:R) :=
  le_trans (ceilUpperCF a) (castMonoCF h)

theorem nat_floor_le_ceil (a:R) : Nat.floor a≤Nat.ceil a := by
  cases le_total a 0 with
  | inl h=>rw [nat_floor_of_nonpos h];exact Nat.zero_le _
  | inr ha=>exact castLeCF.mp (le_trans (floorLowerCF ha) (ceilUpperCF a))

theorem nat_floor_lt_ceil_of_lt_of_pos {a b:R} (h:a<b) (hp:0<b) : Nat.floor a<Nat.ceil b := by
  cases le_total 0 a with
  | inl ha=>exact (nat_floor_lt ha).mpr (lt_of_lt_of_le h (ceilUpperCF b))
  | inr ha=>
    rw [nat_floor_of_nonpos ha]
    exact nat_ceil_pos.mpr hp
end Strict
end Linear
end Peanlib.NatFloorTransport
