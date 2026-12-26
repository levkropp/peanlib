import FactorDvdBridge
import Mathlib.Data.Nat.Factorization.Basic
open FactorDvdPA.Compare
-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace FactorDvdPA.MathlibView
open FactorDvdPA.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := FactorDvdPA.Compare.mulAssoc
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

end FactorDvdPA.MathlibView

namespace FactorDvdPA.FactorizationView
open FactorDvdPA.Compare FactorDvdPA.ValuationView

def primeDecision (p : Nat) : Decidable (FactorDvdPA.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((FactorDvdPA.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (FactorDvdPA.MathlibView.prime p) (primeDecision p) (FactorDvdPA.ValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = FactorDvdPA.ValuationView.scalarFactor n p := by
  cases FactorDvdPA.ValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor FactorDvdPA.ValuationView.scalarFactor
    rw [if_pos ((FactorDvdPA.MathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor FactorDvdPA.ValuationView.scalarFactor
    rw [if_neg (fun hp => h ((FactorDvdPA.MathlibView.primeIff p).mpr hp)), if_neg h]


end FactorDvdPA.FactorizationView
namespace FactorDvdPA.StructuralExtra
theorem exact : ∀ {_x0 : Nat} {_x1 : Nat} {_x2 : Nat} (_x3 : (FactorDvdPA.MathlibView.prime _x0)) (_x4 : (¬ (_x2 = (0:Nat)))), (((Nat.pow _x0 _x1) ∣ _x2) ↔ (_x1 ≤ (FactorDvdPA.FactorizationView.scalarFactor _x2 _x0))) := by
  intro x0 x1 x2 x3 x4
  simp only [FactorDvdPA.FactorizationView.scalarFactorEq] at *
  have certificate := FactorDvdPA.Structural.original x0 x1 x2 ( (FactorDvdPA.MathlibView.primeIff _).mpr ( x3 ) ) (fun h0 => ( x4 ) ( h0 ))
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end FactorDvdPA.StructuralExtra
#print axioms FactorDvdPA.StructuralExtra.exact
