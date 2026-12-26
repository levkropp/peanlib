import GraphBridge
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Lean.Util.CollectAxioms
namespace Peanlib.RatValuation
open Peanlib.Compare
abbrev V := Peanlib.ValuationView.padicValNat
def I (p : Nat) (z : Int) : Nat := V p z.natAbs
def R (p : Nat) (q : Rat) : Int :=
  Int.ofNat (I p q.num) - Int.ofNat (V p q.den)
theorem absNegOfNat (a : Nat) : (-(Int.ofNat a)).natAbs = a := by
  cases a <;> rfl
theorem absMul (a b : Int) : (a*b).natAbs = a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => exact absNegOfNat (a*(b+1))
  | negSucc a =>
    cases b with
    | ofNat b => exact absNegOfNat ((a+1)*b)
    | negSucc b => rfl
theorem absZero (z : Int) : z.natAbs = 0 ↔ z=0 := by
  constructor
  · intro h
    cases z with
    | ofNat n => exact congrArg Int.ofNat h
    | negSucc n => exact False.elim (Nat.noConfusion h)
  · intro h
    exact congrArg Int.natAbs h
theorem absNonzero {z : Int} (h : z ≠ 0) : z.natAbs ≠ 0 :=
  fun e => h ((absZero z).mp e)
theorem dvdAbs (p : Nat) (z : Int) : (Int.ofNat p) ∣ z ↔ p ∣ z.natAbs := by
  constructor
  · rintro ⟨w,e⟩
    exact ⟨w.natAbs,(congrArg Int.natAbs e).trans (absMul (Int.ofNat p) w)⟩
  · rintro ⟨w,e⟩
    cases z with
    | ofNat z => exact ⟨Int.ofNat w,congrArg Int.ofNat e⟩
    | negSucc z =>
      refine ⟨-(Int.ofNat w),?_⟩
      cases w with
      | zero =>
        change z+1=p*0 at e
        rw [Nat.mul_zero] at e
        exact False.elim (Nat.noConfusion e)
      | succ w =>
        change Int.negSucc z = -(Int.ofNat (p*(w+1)))
        rw [← e]
        rfl
theorem ofNatPow (p n : Nat) : Int.pow (Int.ofNat p) n = Int.ofNat (Nat.pow p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.pow (Int.ofNat p) n * Int.ofNat p = Int.ofNat (Nat.pow p n * p)
    rw [ih]
    rfl
theorem dvdPowAbs (p n : Nat) (z : Int) : Int.pow (Int.ofNat p) n ∣ z ↔ Nat.pow p n ∣ z.natAbs :=
  Eq.mpr (congrArg (fun a : Int => a ∣ z ↔ Nat.pow p n ∣ z.natAbs) (ofNatPow p n)) (dvdAbs (Nat.pow p n) z)
theorem intOfNatSubZero (n : Nat) : Int.ofNat n - Int.ofNat 0 = Int.ofNat n := by
  change Int.ofNat (n+0) = Int.ofNat n
  exact congrArg Int.ofNat (Nat.add_zero n)
theorem gcdOne (a : Nat) : Nat.Coprime a 1 :=
  dvdEqual (gcdGreatest a 1).2.1 ⟨Nat.gcd a 1,(Nat.one_mul _).symm⟩
def rint (z : Int) : Rat :=
  ⟨z,1,fun e=>Nat.noConfusion e,gcdOne z.natAbs⟩
def rnat (n : Nat) : Rat := rint (Int.ofNat n)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.V
#print axioms Peanlib.RatValuation.I
#print axioms Peanlib.RatValuation.R
#print axioms Peanlib.RatValuation.absMul
#print axioms Peanlib.RatValuation.absZero
#print axioms Peanlib.RatValuation.absNonzero
#print axioms Peanlib.RatValuation.dvdAbs
#print axioms Peanlib.RatValuation.dvdPowAbs
#print axioms Peanlib.RatValuation.intOfNatSubZero
#print axioms Peanlib.RatValuation.gcdOne
#print axioms Peanlib.RatValuation.rint
#print axioms Peanlib.RatValuation.rnat

-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace Peanlib.MathlibView
open Peanlib.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n

abbrev unit (a : Nat) := @IsUnit Nat natMonoid a
abbrev prime (a : Nat) := @Irreducible Nat natMonoid a

theorem unitIff (n : Nat) : unit n ↔ n = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact dvdEqual (a := u.val) (b := 1) ⟨u.inv,u.val_inv.symm⟩ ⟨u.val,(Nat.one_mul _).symm⟩
  · intro e
    subst n
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem lower (n : Nat) (h : prime n) : 1 < n := by
  cases n with
  | zero =>
    have f : ¬unit 0 := fun u => Nat.noConfusion ((unitIff 0).mp u)
    exact False.elim ((h.isUnit_or_isUnit (a := 0) (b := 0) rfl).elim f f)
  | succ n =>
    cases n with
    | zero => exact False.elim (h.not_isUnit ((unitIff _).mpr rfl))
    | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem primeIff (n : Nat) : primeNat n ↔ prime n := by
  constructor
  · intro h
    refine ⟨fun u => Nat.ne_of_gt h.1 ((unitIff n).mp u),?_⟩
    intro a b e
    have e' : n = a*b := e
    cases h.2 a ⟨b,e'⟩ with
    | inl one => exact .inl ((unitIff a).mpr one)
    | inr full =>
      have pos : 0 < n := Nat.lt_trans (Nat.succ_pos 0) h.1
      subst a
      exact .inr ((unitIff b).mpr (mulCancel pos (e'.symm.trans (Nat.mul_one n).symm)))
  · intro h
    refine ⟨lower n h,?_⟩
    rintro d ⟨k,e⟩
    cases h.isUnit_or_isUnit (a := d) (b := k) e with
    | inl u => exact .inl ((unitIff d).mp u)
    | inr u =>
      have one := (unitIff k).mp u
      exact .inr ((Nat.mul_one d).symm.trans ((congrArg (d * ·) one.symm).trans e.symm))

theorem mapIff {A B C D : Prop} (x : A ↔ C) (y : B ↔ D) : (A ↔ B) ↔ (C ↔ D) :=
  ⟨fun h => x.symm.trans (h.trans y), fun h => x.trans (h.trans y.symm)⟩

end Peanlib.MathlibView

#print axioms Peanlib.MathlibView.natMonoid
#print axioms Peanlib.MathlibView.primeIff
#print axioms Peanlib.MathlibView.lower
