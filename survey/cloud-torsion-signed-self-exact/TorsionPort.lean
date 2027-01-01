import GroupPowerPort
import Mathlib.Algebra.Group.Torsion
namespace Peanlib.CloudTorsion
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
private theorem zeroScalar {M:Type u} [AddMonoid M] (n:Nat) : n•(0:M)=0 := by
  refine propagate (fun n=>n•(0:M)=0) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k ih;rw [succ_nsmul,ih,add_zero]
section Mul
variable {G:Type u} [g : Group G] [IsMulTorsionFree G] {n:Int} {a:G}
local instance (priority:=4000) cleanDiv : DivInvMonoid G := g.toDivisionMonoid.toDivInvMonoid
local instance (priority:=4000) cleanInv : Inv G := cleanDiv.toInv
local instance (priority:=4000) cleanMon : Monoid G := cleanDiv.toMonoid
local instance (priority:=4000) cleanOne : One G := cleanMon.toMulOneClass.toOne
local instance (priority:=4000) cleanMul : Mul G := cleanMon.toSemigroup.toMul
local instance (priority:=4000) cleanNPow : Pow G Nat := ⟨fun a n=>cleanMon.toNPow.npow n a⟩
local instance (priority:=4000) cleanZPow : Pow G Int := ⟨fun a n=>cleanDiv.toZPow.zpow n a⟩
private theorem invOneClean : (1:G)⁻¹=1 := g.toDivisionMonoid.inv_eq_of_mul 1 1 (one_mul _)
private theorem oneZClean (k:Int):(1:G)^k=1 := by
  cases k with
  | ofNat k =>
    change (1:G)^(k:Int)=1
    rw [natCastZPower,onePower]
  | negSucc k => rw [negSuccZPower,onePower,invOneClean]
private theorem powInjective (k:Int) (hk:k≠0) : Function.Injective (fun a:G=>a^k) := by
  intro a b e
  cases k with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ k =>
      change a^(k.succ:Int)=b^(k.succ:Int) at e
      rw [natCastZPower,natCastZPower] at e
      exact IsMulTorsionFree.pow_left_injective (fun h=>Nat.noConfusion h) e
  | negSucc k =>
    change a^(Int.negSucc k)=b^(Int.negSucc k) at e
    rw [negSuccZPower,negSuccZPower] at e
    have ee := congrArg Inv.inv e
    rw [inv_inv,inv_inv] at ee
    exact IsMulTorsionFree.pow_left_injective (fun h=>Nat.noConfusion h) ee
theorem zpowOneLeft (hn:n≠0):a^n=1↔a=1 :=
  ⟨fun h=>powInjective n hn (h.trans (oneZClean n).symm),fun h=>h.symm ▸ oneZClean n⟩
theorem zpowOne : a^n=1 ↔ a=1∨n=0 := by
  refine ⟨?_,?_⟩
  · intro h
    cases n with
    | ofNat k =>
      cases k with
      | zero=> exact Or.inr rfl
      | succ k=> exact Or.inl ((zpowOneLeft (show (Int.ofNat k.succ)≠0 from fun e=>Nat.noConfusion (Int.ofNat.inj e))).mp h)
    | negSucc k => exact Or.inl ((zpowOneLeft (show Int.negSucc k≠0 from fun e=>Int.noConfusion e)).mp h)
  · intro h
    cases h with
    | inl h => exact h.symm ▸ oneZClean n
    | inr h => exact h.symm ▸ DivInvMonoid.zpow_zero' a
theorem zpowOneRight (ha:a≠1):a^n=1↔n=0 :=
  ⟨fun h=>(zpowOne.mp h).resolve_left ha,fun h=>h.symm ▸ DivInvMonoid.zpow_zero' a⟩
private theorem squareOne : a^2=1↔a=1 := by
  refine ⟨fun h=>IsMulTorsionFree.pow_left_injective (show (2:Nat)≠0 from Nat.noConfusion) (h.trans (onePower 2).symm),?_⟩
  intro h; exact h.symm ▸ onePower 2
theorem selfEqInv : a=a⁻¹↔a=1 := by
  refine ⟨?_,?_⟩
  · intro h
    apply squareOne.mp
    calc
      a^2=a*a := by rw [leftSucc,pow_succ,pow_zero,one_mul]
      _=a*a⁻¹ := congrArg (a*·) h
      _=1 := mul_inv_cancel a
  · intro h;rw [h,invOneClean]
theorem invEqSelf : a⁻¹=a↔a=1 := ⟨fun h=>selfEqInv.mp h.symm,fun h=>(selfEqInv.mpr h).symm⟩
theorem selfNeInv : a≠a⁻¹↔a≠1 := ⟨fun h e=>h (selfEqInv.mpr e),fun h e=>h (selfEqInv.mp e)⟩
theorem invNeSelf : a⁻¹≠a↔a≠1 := ⟨fun h e=>h (invEqSelf.mpr e),fun h e=>h (invEqSelf.mp e)⟩
end Mul
section Add
variable {G:Type u} [g : AddGroup G] [IsAddTorsionFree G] {n:Int} {a:G}
local instance (priority:=4000) cleanSub : SubNegMonoid G := g.toSubtractionMonoid.toSubNegMonoid
local instance (priority:=4000) cleanNeg : Neg G := cleanSub.toNeg
local instance (priority:=4000) cleanAdd : AddMonoid G := cleanSub.toAddMonoid
local instance (priority:=4000) cleanZero : Zero G := cleanAdd.toAddZeroClass.toZero
local instance (priority:=4000) cleanPlus : Add G := cleanAdd.toAddSemigroup.toAdd
local instance (priority:=4000) cleanNSMul : SMul Nat G := ⟨cleanAdd.toNSMul.nsmul⟩
local instance (priority:=4000) cleanZSMul : SMul Int G := ⟨cleanSub.toZSMul.zsmul⟩
private theorem negZeroClean : -(0:G)=0 := g.toSubtractionMonoid.neg_eq_of_add 0 0 (zero_add _)
private theorem zeroZScalar (k:Int) : k•(0:G)=0 := by
  cases k with
  | ofNat k=> change (k:Int)•(0:G)=0;rw [natCastScalar,zeroScalar]
  | negSucc k=>rw [negSuccScalar,zeroScalar,negZeroClean]
private theorem scalarInjective (k:Int) (hk:k≠0):Function.Injective (fun a:G=>k•a) := by
  intro a b e
  cases k with
  | ofNat k=>
    cases k with
    | zero=>exact False.elim (hk rfl)
    | succ k=>
      change (k.succ:Int)•a=(k.succ:Int)•b at e
      rw [natCastScalar,natCastScalar] at e
      exact IsAddTorsionFree.nsmul_right_injective (fun h=>Nat.noConfusion h) e
  | negSucc k=>
    change Int.negSucc k•a=Int.negSucc k•b at e
    rw [negSuccScalar,negSuccScalar] at e
    have ee:=congrArg Neg.neg e
    rw [neg_neg,neg_neg] at ee
    exact IsAddTorsionFree.nsmul_right_injective (fun h=>Nat.noConfusion h) ee
private theorem scalarZeroLeft (hn:n≠0):n•a=0↔a=0 :=
  ⟨fun h=>scalarInjective n hn (h.trans (zeroZScalar n).symm),fun h=>h.symm ▸ zeroZScalar n⟩
theorem zsmulZero : n•a=0↔a=0∨n=0 := by
  refine ⟨?_,?_⟩
  · intro h
    cases n with
    | ofNat k=>
      cases k with
      | zero=>exact Or.inr rfl
      | succ k=>exact Or.inl ((scalarZeroLeft (show Int.ofNat k.succ≠0 from fun e=>Nat.noConfusion (Int.ofNat.inj e))).mp h)
    | negSucc k=>exact Or.inl ((scalarZeroLeft (show Int.negSucc k≠0 from fun e=>Int.noConfusion e)).mp h)
  · intro h
    cases h with
    | inl h=>exact h.symm ▸ zeroZScalar n
    | inr h=>exact h.symm ▸ SubNegMonoid.zsmul_zero' a
private theorem doubleZero : (2:Nat)•a=0↔a=0 := by
  refine ⟨fun h=>IsAddTorsionFree.nsmul_right_injective (show (2:Nat)≠0 from Nat.noConfusion) (h.trans (zeroScalar 2).symm),?_⟩
  intro h;exact h.symm ▸ zeroScalar 2
theorem selfEqNeg : a=-a↔a=0 := by
  refine ⟨?_,?_⟩
  · intro h;apply doubleZero.mp
    calc
      (2:Nat)•a=a+a := by rw [scalarSuccLeft,succ_nsmul,zero_nsmul,zero_add]
      _=a+-a := congrArg (a+·) h
      _=0 := add_neg_cancel a
  · intro h;rw [h,negZeroClean]
theorem negEqSelf : -a=a↔a=0 := ⟨fun h=>selfEqNeg.mp h.symm,fun h=>(selfEqNeg.mpr h).symm⟩
theorem selfNeNeg : a≠-a↔a≠0 := ⟨fun h e=>h (selfEqNeg.mpr e),fun h e=>h (selfEqNeg.mp e)⟩
theorem negNeSelf : -a≠a↔a≠0 := ⟨fun h e=>h (negEqSelf.mpr e),fun h e=>h (negEqSelf.mp e)⟩
end Add
end Peanlib.CloudTorsion
#print axioms Peanlib.CloudTorsion.zpowOneLeft
#print axioms Peanlib.CloudTorsion.zpowOne
#print axioms Peanlib.CloudTorsion.zpowOneRight
#print axioms Peanlib.CloudTorsion.selfEqInv
#print axioms Peanlib.CloudTorsion.invEqSelf
#print axioms Peanlib.CloudTorsion.selfNeInv
#print axioms Peanlib.CloudTorsion.invNeSelf
#print axioms Peanlib.CloudTorsion.zsmulZero
#print axioms Peanlib.CloudTorsion.selfEqNeg
#print axioms Peanlib.CloudTorsion.negEqSelf
#print axioms Peanlib.CloudTorsion.selfNeNeg
#print axioms Peanlib.CloudTorsion.negNeSelf
