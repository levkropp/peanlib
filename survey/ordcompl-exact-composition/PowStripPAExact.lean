import PowStripPABridge
import Mathlib.Data.Nat.Factorization.Basic
open PowStripPA.Compare
-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace PowStripPA.MathlibView
open PowStripPA.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := PowStripPA.Compare.mulAssoc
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

end PowStripPA.MathlibView

namespace PowStripPA.FactorizationView
open PowStripPA.Compare PowStripPA.ValuationView

def primeDecision (p : Nat) : Decidable (PowStripPA.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((PowStripPA.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (PowStripPA.MathlibView.prime p) (primeDecision p) (PowStripPA.ValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = PowStripPA.ValuationView.scalarFactor n p := by
  cases PowStripPA.ValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor PowStripPA.ValuationView.scalarFactor
    rw [if_pos ((PowStripPA.MathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor PowStripPA.ValuationView.scalarFactor
    rw [if_neg (fun hp => h ((PowStripPA.MathlibView.primeIff p).mpr hp)), if_neg h]


end PowStripPA.FactorizationView
namespace PowStripPA.StructuralExtra
theorem exact : ∀ (_x0 : Nat) (_x1 : Nat) {_x2 : Nat} (_x3 : (PowStripPA.MathlibView.prime _x2)), ((((Nat.pow _x2 _x1) * _x0) / (Nat.pow _x2 (PowStripPA.FactorizationView.scalarFactor ((Nat.pow _x2 _x1) * _x0) _x2))) = (_x0 / (Nat.pow _x2 (PowStripPA.FactorizationView.scalarFactor _x0 _x2)))) := by
  intro x0 x1 x2 x3
  simp only [PowStripPA.FactorizationView.scalarFactorEq] at *
  have certificate := PowStripPA.Structural.original x0 x1 x2 ( (PowStripPA.MathlibView.primeIff _).mpr ( x3 ) )
  exact ( certificate )
end PowStripPA.StructuralExtra
#print axioms PowStripPA.StructuralExtra.exact
