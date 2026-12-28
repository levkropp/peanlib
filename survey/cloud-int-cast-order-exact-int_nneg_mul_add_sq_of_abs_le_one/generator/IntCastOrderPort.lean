-- Signed order gap and finite-prefix transport from the independently checked joint PA certificate.
import IntCastArithmeticPort
import NatCastOrderPort
import SignedGapPAHost
import Mathlib.Algebra.Order.Ring.Cast
namespace Peanlib.CloudIntCastOrder
open Peanlib.CloudIntCastArithmetic
universe u
local instance cleanNeg {R : Type u} [g : AddGroupWithOne R] : Neg R :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZero {R : Type u} [g : AddGroupWithOne R] : Zero R :=
  g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
local instance cleanSub {R : Type u} [g : AddGroupWithOne R] : Sub R :=
  g.toAddGroup.toSubNegMonoid.toSub
section Ordered
variable {R : Type u} [AddCommGroupWithOne R] [PartialOrder R] [AddLeftMono R]
  [ZeroLEOneClass R]

-- SignedGapPAHost exposes the existing actual PA checked exactLE/LT bridge
-- under separate module/namespace (see README for no-renaming-old-receipt rule).
-- Every signed order comparison uses the finite native cast trace and the
-- complete checked PA finite signed gap, not source theorem reflexivity.
theorem monoInt : ∀ {a b : Int}, Int.le a b → (a : R) ≤ (b : R) := by
  intro a b h
  refine Peanlib.SignedGapPAHost.elimLE h ?_
  intro k hk
  have e : (a : R)+(k : R)=(b : R) := by
    calc
      (a : R)+(k : R) = ((Int.add a (Int.ofNat k) : Int) : R) := by
        rw [show Int.add a (Int.ofNat k)=a+Int.ofNat k from rfl,iAdd,ofNatCF]
      _ = (b : R) := congrArg (Int.cast : Int→R) hk
  rw [←e]
  exact le_add_of_nonneg_right (Peanlib.CloudNatCastOrder.castNonneg k)

theorem nonnegInt : ∀ {n : Int}, Int.le (Int.ofNat 0) n → (0 : R)≤n := by
  intro n h
  have q := (monoInt (R:=R)) h
  rw [iZero] at q
  exact q


-- Complete signed order dichotomy through the actual Nat difference code.
private theorem ltOrGePairs (a b c d : Nat) :
    Int.lt (Peanlib.CheckedQuad.Difference.value a b) (Peanlib.CheckedQuad.Difference.value c d) ∨
    Int.le (Peanlib.CheckedQuad.Difference.value c d) (Peanlib.CheckedQuad.Difference.value a b) := by
  open Peanlib.CheckedQuad.Difference in
  cases Nat.lt_or_ge (a+d) (b+c) with
  | inl h =>
    apply Or.inl
    change Int.le (value a b + Int.ofNat 1) (value c d)
    rw [← pos 1,← add,Nat.add_zero]
    apply (le (a+1) b c d).mpr
    rw [Nat.add_right_comm a 1 d]
    exact h
  | inr h =>
    apply Or.inr
    apply (le c d a b).mpr
    rw [Nat.add_comm c b,Nat.add_comm d a]
    exact h

private theorem ltOrGeCF (a b : Int) : Int.lt a b ∨ Int.le b a := by
  open Peanlib.SignedGapPAHost in
  have q := ltOrGePairs (reprPair a).1 (reprPair a).2 (reprPair b).1 (reprPair b).2
  rw [reprEq,reprEq] at q
  exact q

variable [NeZero (1 : R)]

theorem strictMonoInt : ∀ {a b : Int}, Int.lt a b → (a : R)<(b : R) := by
  intro a b h
  refine Peanlib.SignedGapPAHost.elimLT h ?_
  intro k hk
  have e : (a : R)+(k.succ : R)=(b : R) := by
    calc
      (a : R)+(k.succ : R) = ((Int.add a (Int.ofNat k.succ) : Int) : R) := by
        rw [show Int.add a (Int.ofNat k.succ)=a+Int.ofNat k.succ from rfl,iAdd,ofNatCF]
      _ = (b : R) := congrArg (Int.cast : Int→R) hk
  have p : (0 : R)<(k.succ : R) := by
    rw [Nat.cast_succ]; exact Peanlib.CloudNatCastOrder.castAddOnePos k
  have lm : (a : R)≤b := e ▸ (le_add_of_nonneg_right (Peanlib.CloudNatCastOrder.castNonneg k.succ))
  refine lt_of_le_of_ne lm ?_
  intro eq
  have z : (a : R)+0=(a : R)+(k.succ : R) := (add_zero _).trans (eq.trans e.symm)
  have hz := congrArg (fun t : R => -(a : R)+t) z
  rw [←add_assoc,←add_assoc,neg_add_cancel,zero_add,zero_add] at hz
  exact lt_irrefl (0:R) (hz.symm ▸ p)

theorem leInt {m n : Int} : (m : R)≤n ↔ Int.le m n := by
  constructor
  · intro h
    cases ltOrGeCF n m with
    | inl lt => exact False.elim (not_le_of_gt ((strictMonoInt (R:=R)) lt) h)
    | inr le => exact le
  · intro h; exact monoInt (R:=R) h

theorem ltInt {m n : Int} : (m : R)<n ↔ Int.lt m n := by
  constructor
  · intro h
    cases ltOrGeCF m n with
    | inl lt => exact lt
    | inr le => exact False.elim (not_le_of_gt h ((monoInt (R:=R)) le))
  · intro h; exact strictMonoInt (R:=R) h

theorem nonnegIff : ∀ {n : Int}, (0 : R)≤n ↔ Int.le (Int.ofNat 0) n := by
  intro n; rw [←(iZero (R:=R))]; exact leInt

theorem nonposInt {n : Int} : (n : R)≤0 ↔ Int.le n (Int.ofNat 0) := by
  rw [←(iZero (R:=R))]; exact leInt

theorem posInt {n : Int} : (0 : R)<n ↔ Int.lt (Int.ofNat 0) n := by
  rw [←(iZero (R:=R))]; exact ltInt

theorem ltZeroInt {n : Int} : (n : R)<0 ↔ Int.lt n (Int.ofNat 0) := by
  rw [←(iZero (R:=R))]; exact ltInt
end Ordered

-- Full original linear ordered ring carrier; explicit direct supplied order
-- projections avoid the axiom-bearing instance synthesis shortcuts.
section LinearOrderedRing
variable {R : Type u} [Ring R] [l : LinearOrder R]
local instance cleanLinearPartial : PartialOrder R := l.toPartialOrder
variable [o : IsStrictOrderedRing R]
local instance ringOrderMono : AddLeftMono R where
  elim := fun a _ _ h => o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ h a
local instance ringZeroOne : ZeroLEOneClass R := o.toZeroLEOneClass

theorem oneInt : ((Int.ofNat 1 : Int) : R)=1 := (ofNatCF 1).trans Nat.cast_one

theorem oneLePos {a : Int} (h : Int.lt (Int.ofNat 0) a) : (1 : R)≤a := by
  have q := (monoInt (R:=R)) (show Int.le (Int.ofNat 1) a from h)
  rw [oneInt] at q
  exact q

theorem leNegOne {a : Int} (h : Int.lt a (Int.ofNat 0)) : (a : R)≤-(1:R) := by
  have qR := monoInt (R:=R) (show Int.le (Int.add a (Int.ofNat 1)) (Int.ofNat 0) from h)
  change ((a + Int.ofNat 1 : Int) : R) ≤ ((Int.ofNat 0 : Int) : R) at qR
  rw [iAdd,oneInt,iZero] at qR
  have q' := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ qR (-(1:R))
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at q'
  exact q'

private theorem leAntisymmCF {a b : Int} (h : Int.le a b) (k : Int.le b a) : a=b := by
  open Peanlib.SignedGapPAHost in
  open Peanlib.CheckedQuad.Difference in
  have ha := reprEq a
  have hb := reprEq b
  rw [←ha,←hb] at h k ⊢
  apply (eq _ _ _ _).mpr
  have h' := (le _ _ _ _).mp h
  have k' := (le _ _ _ _).mp k
  rw [Nat.add_comm (reprPair b).1 (reprPair a).2,Nat.add_comm (reprPair b).2 (reprPair a).1] at k'
  exact Nat.le_antisymm h' k'

variable (R) in
theorem neZeroSides {n : Int} (hn : n≠Int.ofNat 0) : (n : R)≤-(1:R) ∨ 1≤(n : R) := by
  cases ltOrGeCF n (Int.ofNat 0) with
  | inl h => exact Or.inl (leNegOne h)
  | inr h =>
    cases ltOrGeCF (Int.ofNat 0) n with
    | inl k => exact Or.inr (oneLePos k)
    | inr k => exact False.elim (hn (leAntisymmCF k h))

local instance cleanLinearMin : Min R := l.toMin
local instance cleanLinearMax : Max R := l.toMax

private theorem leTotalCF (a b : Int) : Int.le a b ∨ Int.le b a := by
  open Peanlib.SignedGapPAHost in
  open Peanlib.CheckedQuad.Difference in
  have ha := reprEq a
  have hb := reprEq b
  rw [←ha,←hb]
  rcases Nat.le_total ((reprPair a).1+(reprPair b).2) ((reprPair a).2+(reprPair b).1) with h|h
  · exact Or.inl ((le _ _ _ _).mpr h)
  · apply Or.inr
    apply (le _ _ _ _).mpr
    rw [Nat.add_comm (reprPair b).1 (reprPair a).2,Nat.add_comm (reprPair b).2 (reprPair a).1]
    exact h

theorem minInt {a b : Int} : ((min a b : Int) : R)=min (a : R) b := by
  have native : min a b = @ite Int (Int.le a b) (Int.decLe a b) a b := rfl
  rw [native,l.min_def]
  cases Int.decLe a b with
  | isTrue h =>
    rw [if_pos (show Int.le a b from h),if_pos (monoInt (R:=R) h)]
  | isFalse h =>
    rw [if_neg (show ¬Int.le a b from h)]
    have ba : Int.le b a := (leTotalCF a b).elim (fun k=>False.elim (h k)) id
    have hb : (b : R)≤(a : R) := monoInt (R:=R) ba
    cases l.toDecidableLE (a:R) (b:R) with
    | isTrue hR =>
      rw [if_pos hR]
      exact l.toPartialOrder.le_antisymm _ _ hb hR
    | isFalse hR => rw [if_neg hR]

theorem maxInt {a b : Int} : ((max a b : Int) : R)=max (a : R) b := by
  have native : max a b = @ite Int (Int.le a b) (Int.decLe a b) b a := rfl
  rw [native,l.max_def]
  cases Int.decLe a b with
  | isTrue h =>
    rw [if_pos (show Int.le a b from h),if_pos (monoInt (R:=R) h)]
  | isFalse h =>
    rw [if_neg (show ¬Int.le a b from h)]
    have ba : Int.le b a := (leTotalCF a b).elim (fun k=>False.elim (h k)) id
    have hb : (b : R)≤(a : R) := monoInt (R:=R) ba
    cases l.toDecidableLE (a:R) (b:R) with
    | isTrue hR =>
      rw [if_pos hR]
      exact l.toPartialOrder.le_antisymm _ _ hR hb
    | isFalse hR => rw [if_neg hR]

theorem absInt {a : Int} : ((max a (Int.neg a) : Int) : R)=max (a : R) (-(a : R)) := by
  rw [maxInt]
  change max (a : R) ((-a : Int) : R)=max (a : R) (-(a : R))
  rw [iNeg]

private theorem mulNonnegCF (a b : R) (ha : 0≤a) (hb : 0≤b) : (0:R)≤a*b := by
  cases l.toDecidableEq a 0 with
  | isTrue e => rw [e,zero_mul]
  | isFalse e =>
    cases l.toDecidableEq b 0 with
    | isTrue f => rw [f,mul_zero]
    | isFalse f =>
      have hap : (0:R)<a := lt_of_le_of_ne ha (fun q=>e q.symm)
      have hbp : (0:R)<b := lt_of_le_of_ne hb (fun q=>f q.symm)
      have h := o.toPosMulStrictMono.mul_lt_mul_of_pos_left hap hbp
      rw [mul_zero] at h
      exact le_of_lt h
private theorem mulNonposCF (a b : R) (ha : a≤0) (hb : b≤0) : (0:R)≤a*b := by
  have hna := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ ha (-a)
  rw [add_neg_cancel,zero_add] at hna
  have hnb := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ hb (-b)
  rw [add_neg_cancel,zero_add] at hnb
  have h := mulNonnegCF (-a) (-b) hna hnb
  rw [neg_mul,mul_neg,neg_neg] at h
  exact h

-- Full linear-ordered-ring quadratic source.  The actual integer sign
-- alternatives and their unit bounds come from the checked signed PA gap.
theorem mulAddSquareNonneg {x : R} (n : Int) (hx : max x (-x) ≤ 1) :
    (0 : R)≤(n:R)*x+(n:R)*(n:R) := by
  have hBounds : x≤(1:R) ∧ -x≤(1:R) := by
    rw [l.max_def] at hx
    cases l.toDecidableLE x (-x) with
    | isTrue h =>
      rw [if_pos h] at hx
      exact ⟨le_trans h hx,hx⟩
    | isFalse h =>
      rw [if_neg h] at hx
      have k : -x≤x := (l.le_total x (-x)).elim (fun k=>False.elim (h k)) id
      exact ⟨hx,le_trans k hx⟩
  have q := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ hBounds.2 x
  rw [add_neg_cancel] at q
  have lo := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ q (-(1:R))
  rw [zero_add,add_assoc,add_neg_cancel,add_zero] at lo
  have oneNonneg : (0:R)≤1 := o.toZeroLEOneClass.zero_le_one
  have negOneNonpos := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ oneNonneg (-(1:R))
  rw [zero_add,add_neg_cancel] at negOneNonpos
  rw [←mul_add]
  cases ltOrGeCF n (Int.ofNat 0) with
  | inl h =>
    have hn := leNegOne (R:=R) h
    have hnp : (n:R)≤0 := le_trans hn negOneNonpos
    have q1 := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ hBounds.1 (n:R)
    have q2 := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ hn (1:R)
    rw [add_neg_cancel] at q2
    exact mulNonposCF _ _ hnp (le_trans q1 q2)
  | inr h =>
    cases ltOrGeCF (Int.ofNat 0) n with
    | inl k =>
      have hn := oneLePos (R:=R) k
      have hnp : (0:R)≤n := le_trans oneNonneg hn
      have q1 := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ hn (-(1:R))
      rw [neg_add_cancel] at q1
      have q2 := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ lo (n:R)
      exact mulNonnegCF _ _ hnp (le_trans q1 q2)
    | inr k =>
      have e : n=Int.ofNat 0 := leAntisymmCF k h
      rw [e,iZero,zero_mul]
end LinearOrderedRing
end Peanlib.CloudIntCastOrder
#print axioms Peanlib.CloudIntCastOrder.oneLePos
#print axioms Peanlib.CloudIntCastOrder.leNegOne
#print axioms Peanlib.CloudIntCastOrder.neZeroSides

#print axioms Peanlib.CloudIntCastOrder.minInt
#print axioms Peanlib.CloudIntCastOrder.maxInt
#print axioms Peanlib.CloudIntCastOrder.absInt

#print axioms Peanlib.CloudIntCastOrder.mulAddSquareNonneg
