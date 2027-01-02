import CleanIntRing
import NatUnitReplay
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.Algebra.Order.Ring.Abs
namespace Peanlib.UnitAbs
open Peanlib.CleanIntRing
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option warn.classDefReducibility false

local instance : Semiring Int := semiring
local instance {S : Type*} [LinearOrder S] : PartialOrder S := LinearOrder.toPartialOrder
local instance {R : Type*} [AddGroup R] : Neg R := SubNegMonoid.toNeg (self := AddGroup.toSubNegMonoid)
local instance {R : Type*} [LinearOrder R] : Max R := LinearOrder.toMax
abbrev U := @Units Int monoidZero.toMonoid

theorem natMulOne (a b : Nat) (e : a*b=1) : a=1∧b=1 := by
  apply Decidable.byContradiction
  intro no
  exact NatUnitReplay.exportedNegative (fun v _ => v a b e (fun aa bb => no ⟨aa,bb⟩))

private theorem negOfNatNotOne (n : Nat) : Int.negOfNat n ≠ 1 := by
  cases n <;> intro h <;> cases h

theorem unitSign (u : U) : u.val=1 ∨ u.val=(-1 : Int) := by
  rcases u with ⟨a,b,e,_⟩
  change Int.mul a b=1 at e
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      change Int.ofNat (a*b)=Int.ofNat 1 at e
      exact Or.inl (congrArg Int.ofNat (natMulOne a b (Int.ofNat.inj e)).1)
    | negSucc b =>
      change Int.negOfNat (a*b.succ)=1 at e
      exact False.elim (negOfNatNotOne _ e)
  | negSucc a =>
    cases b with
    | ofNat b =>
      change Int.negOfNat (a.succ*b)=1 at e
      exact False.elim (negOfNatNotOne _ e)
    | negSucc b =>
      change Int.ofNat (a.succ*b.succ)=Int.ofNat 1 at e
      have ha:= (natMulOne a.succ b.succ (Int.ofNat.inj e)).1
      have h : a=0 := Nat.succ.inj ha
      subst a
      exact Or.inr rfl

theorem absOne {R S : Type*} [Semiring R] [Nontrivial R]
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] (abv : AbsoluteValue R S) :
    abv.toFun 1 = 1 := by
  let x:=abv.toFun 1
  have hx : x*x=x := (abv.map_mul' 1 1).symm.trans (congrArg abv.toFun (one_mul 1))
  have hn : x≠0 := fun eq => one_ne_zero ((abv.eq_zero' 1).mp eq)
  have hp : 0<x := lt_of_le_of_ne (abv.nonneg' 1) (Ne.symm hn)
  have a : ¬1<x := by
    intro h
    have hh:=mul_lt_mul_of_pos_right h hp
    rw [one_mul,hx] at hh
    exact (lt_irrefl x) hh
  have b : ¬x<1 := by
    intro h
    have hh:=mul_lt_mul_of_pos_right h hp
    rw [one_mul,hx] at hh
    exact (lt_irrefl x) hh
  exact le_antisymm (le_of_not_gt a) (le_of_not_gt b)

theorem absSquareOne {R S : Type*} [Semiring R] [Nontrivial R]
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] (abv : AbsoluteValue R S)
    (a : R) (h : a*a=1) : abv.toFun a=1 := by
  let x:=abv.toFun a
  have hx : x*x=1 := (abv.map_mul' a a).symm.trans ((congrArg abv.toFun h).trans (absOne abv))
  have an : a≠0 := by
    intro e
    rw [e,zero_mul] at h
    exact one_ne_zero h.symm
  have hn : x≠0 := fun e => an ((abv.eq_zero' a).mp e)
  have hp : 0<x := lt_of_le_of_ne (abv.nonneg' a) (Ne.symm hn)
  have a' : ¬1<x := by
    intro e
    have hh:=mul_lt_mul_of_pos_right e hp
    rw [one_mul,hx] at hh
    exact (lt_asymm e) hh
  have b : ¬x<1 := by
    intro e
    have hh:=mul_lt_mul_of_pos_right e hp
    rw [one_mul,hx] at hh
    exact (lt_asymm e) hh
  exact le_antisymm (le_of_not_gt a') (le_of_not_gt b)

theorem mapUnitsInt {S : Type u} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (abv : AbsoluteValue Int S) (u : U) : abv.toFun u.val = 1 := by
  apply absSquareOne abv
  rcases unitSign u with h | h <;> rw [h] <;> rfl

private theorem negMulL {R : Type*} [Ring R] (a b : R) : (-a)*b = -(a*b) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul,neg_add_cancel,zero_mul])
private theorem negMulR {R : Type*} [Ring R] (a b : R) : a*(-b) = -(a*b) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_add,neg_add_cancel,mul_zero])
private theorem negMulBoth {R : Type*} [Ring R] (a b : R) :
    (-a)*(-b)=a*b := by rw [negMulL,negMulR,neg_neg]
private theorem castMinusOne {R : Type*} [Ring R] : ((Int.negSucc 0 : Int) : R) = -(1:R) :=
  (AddGroupWithOne.intCast_negSucc 0).trans (congrArg Neg.neg (Nat.cast_one : ((1:Nat):R)=1))

theorem mapUnitsIntCast {R : Type u} {S : Type v} [Ring R] [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] [Nontrivial R] (abv : AbsoluteValue R S) (u : U) :
    abv.toFun ((u.val : Int) : R) = 1 := by
  apply absSquareOne abv
  rcases unitSign u with h | h
  · rw [h,Int.cast_one,one_mul]
  · rw [h]
    change ((Int.negSucc 0 : Int) : R) * ((Int.negSucc 0 : Int) : R) = 1
    rw [castMinusOne,negMulBoth,one_mul]

private theorem equalNonnegativeSquares {S : Type*} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] {x y : S} (hx : 0≤x) (hy : 0≤y)
    (hs : x*x=y*y) : x=y := by
  have no (a b : S) (ha : 0≤a) (h : a<b) (e : a*a=b*b) : False := by
    have hp : 0<b := lt_of_le_of_lt ha h
    have h₁ : a*a ≤ a*b := by
      by_cases e : a=0
      · rw [e,zero_mul,zero_mul]
      · exact le_of_lt (mul_lt_mul_of_pos_left h (lt_of_le_of_ne ha (Ne.symm e)))
    have h₂ : a*b < b*b := mul_lt_mul_of_pos_right h hp
    have hlt : a*a<b*b := lt_of_le_of_lt h₁ h₂; rw [e] at hlt; exact (lt_irrefl _) hlt
  exact le_antisymm (le_of_not_gt (fun h => no y x hy h hs.symm)) (le_of_not_gt (fun h => no x y hx h hs))

theorem absNeg {R S : Type*} [Ring R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (abv : AbsoluteValue R S) (y : R) : abv.toFun (-y) = abv.toFun y := by
  refine equalNonnegativeSquares (abv.nonneg' _) (abv.nonneg' _) ?_
  exact (abv.map_mul' (-y) (-y)).symm.trans ((congrArg abv.toFun (negMulBoth y y)).trans (abv.map_mul' y y))

theorem mapUnitsIntSmul {R : Type u} {S : Type v} [Ring R] [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] (abv : AbsoluteValue R S) (u : U) (y : R) :
    abv.toFun (u.val • y) = abv.toFun y := by
  rcases unitSign u with h | h
  · rw [h,one_zsmul]
  · rw [h,neg_one_zsmul]
    exact absNeg abv y

theorem absUnitIntCast {R : Type u} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (u : U) : max ((u.val : Int) : R) (-((u.val : Int) : R)) = 1 := by
  have h₀ : (0:R)≤1 := zero_le_one
  have hn : -(1:R)≤1 := by
    have e := IsOrderedAddMonoid.add_le_add_right (0:R) 1 h₀ (-1)
    rw [add_zero,neg_add_cancel] at e
    exact le_trans e h₀
  rcases unitSign u with h | h
  · rw [h,Int.cast_one,LinearOrder.max_def]
    by_cases hh : (1:R)≤-1
    · rw [if_pos hh]
      exact le_antisymm hn hh
    · exact if_neg hh
  · rw [h]
    change max ((Int.negSucc 0 : Int) : R) (-((Int.negSucc 0 : Int) : R)) = 1
    rw [castMinusOne,neg_neg,LinearOrder.max_def,if_pos hn]

end Peanlib.UnitAbs
#print axioms Peanlib.UnitAbs.natMulOne
#print axioms Peanlib.UnitAbs.unitSign
#print axioms Peanlib.UnitAbs.absOne
#print axioms Peanlib.UnitAbs.absSquareOne
#print axioms Peanlib.UnitAbs.mapUnitsInt

#print axioms Peanlib.UnitAbs.mapUnitsIntCast
#print axioms Peanlib.UnitAbs.absNeg
#print axioms Peanlib.UnitAbs.mapUnitsIntSmul

#print axioms Peanlib.UnitAbs.absUnitIntCast
