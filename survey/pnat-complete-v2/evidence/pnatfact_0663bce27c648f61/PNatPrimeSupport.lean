import Mathlib.Data.PNat.Prime
import GraphSupport
import Lean.Util.CollectAxioms

namespace Peanlib.Compare
def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
end Peanlib.Compare

-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace Peanlib.PNatCompletePrime.MathlibView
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

end Peanlib.PNatCompletePrime.MathlibView

namespace Peanlib.PNatCompletePrime
open Peanlib.Compare
open Peanlib.PNatCompletePrime.MathlibView

abbrev ndvd (a b : Nat) : Prop := ∃ q : Nat, a*q=b
def pmul (a b : PNat) : PNat := ⟨a.val*b.val,Nat.mul_pos a.2 b.2⟩
def pdvd (a b : PNat) : Prop := ∃ q : PNat, b=pmul a q
theorem fromNDvd {a b : PNat} (h : ndvd a.val b.val) : pdvd a b := by
  obtain ⟨q,hq⟩ := h
  cases q with
  | zero =>
    have e : b.val = 0 := hq.symm.trans (Nat.mul_zero _)
    exact False.elim (Nat.not_lt_zero _ (e ▸ (show 0<b.val from b.2)))
  | succ q => exact ⟨⟨q.succ,Nat.succ_pos _⟩,Subtype.ext hq.symm⟩
theorem boundedPrimeRealize (n : Nat) (h : 1<n ∧ ∀ d : Nat, d≤n → ndvd d n → (d=1→False) → d=n) : MathlibView.prime n := by
  apply (MathlibView.primeIff n).mp
  constructor
  · exact h.1
  · intro d hd
    by_cases e : d=1
    · exact Or.inl e
    · exact Or.inr (h.2 d (dvdSmaller hd (Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) h.1))) ((dvdIff _ _).mpr hd) e)
end Peanlib.PNatCompletePrime
#print axioms Peanlib.PNatCompletePrime.MathlibView.natMonoid
#print axioms Peanlib.PNatCompletePrime.MathlibView.primeIff
#print axioms Peanlib.PNatCompletePrime.pmul
#print axioms Peanlib.PNatCompletePrime.pdvd
#print axioms Peanlib.PNatCompletePrime.fromNDvd
#print axioms Peanlib.PNatCompletePrime.boundedPrimeRealize

