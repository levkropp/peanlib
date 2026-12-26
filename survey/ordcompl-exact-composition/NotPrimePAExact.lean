import NotPrimePABridge
import Mathlib.Data.Nat.Factorization.Basic
open NotPrimePA.Compare
-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace NotPrimePA.MathlibView
open NotPrimePA.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := NotPrimePA.Compare.mulAssoc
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

end NotPrimePA.MathlibView

namespace NotPrimePA.FactorizationView
open NotPrimePA.Compare NotPrimePA.ValuationView

def primeDecision (p : Nat) : Decidable (NotPrimePA.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((NotPrimePA.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (NotPrimePA.MathlibView.prime p) (primeDecision p) (NotPrimePA.ValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = NotPrimePA.ValuationView.scalarFactor n p := by
  cases NotPrimePA.ValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor NotPrimePA.ValuationView.scalarFactor
    rw [if_pos ((NotPrimePA.MathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor NotPrimePA.ValuationView.scalarFactor
    rw [if_neg (fun hp => h ((NotPrimePA.MathlibView.primeIff p).mpr hp)), if_neg h]


end NotPrimePA.FactorizationView
namespace NotPrimePA.StructuralExtra
theorem exact : ∀ (_x0 : Nat) (_x1 : Nat) (_x2 : (¬ (NotPrimePA.MathlibView.prime _x1))), ((_x0 / (Nat.pow _x1 (NotPrimePA.FactorizationView.scalarFactor _x0 _x1))) = _x0) := by
  intro x0 x1 x2
  simp only [NotPrimePA.FactorizationView.scalarFactorEq] at *
  have certificate := NotPrimePA.Structural.original x0 x1 (fun h0 => ( x2 ) ( (NotPrimePA.MathlibView.primeIff _).mp ( h0 ) ))
  exact ( certificate )
end NotPrimePA.StructuralExtra
#print axioms NotPrimePA.StructuralExtra.exact
