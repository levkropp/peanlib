import GraphBridge
import Mathlib.Data.Nat.Factorization.PrimePow
open Peanlib.Compare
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

namespace Peanlib.FactorizationView
open Peanlib.Compare Peanlib.ValuationView

def primeDecision (p : Nat) : Decidable (Peanlib.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((Peanlib.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (Peanlib.MathlibView.prime p) (primeDecision p) (Peanlib.ValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = Peanlib.ValuationView.scalarFactor n p := by
  cases Peanlib.ValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor Peanlib.ValuationView.scalarFactor
    rw [if_pos ((Peanlib.MathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor Peanlib.ValuationView.scalarFactor
    rw [if_neg (fun hp => h ((Peanlib.MathlibView.primeIff p).mpr hp)), if_neg h]


end Peanlib.FactorizationView
namespace Peanlib.MathlibView
open Peanlib.Compare
abbrev cleanGenericPrime (p : Nat) := p ≠ 0 ∧ ¬ unit p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b
abbrev cleanPrimePow (n : Nat) := ∃ p k : Nat, cleanGenericPrime p ∧ 0 < k ∧ Nat.pow p k = n

theorem genericToPrime (p : Nat) (h : cleanGenericPrime p) : prime p := by
  refine ⟨h.2.1,?_⟩
  intro a b e
  have hp : 0<p := Nat.zero_lt_of_ne_zero h.1
  have hd : p ∣ a * b := ⟨1,e.symm.trans (Nat.mul_one p).symm⟩
  cases h.2.2 a b hd with
  | inl da =>
    obtain ⟨q,ea⟩ := da
    have eq : p*(q*b)=p := (mulAssoc p q b).symm.trans ((congrArg (·*b) ea.symm).trans e.symm)
    have qb : q*b=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inr ⟨⟨b,q,(Nat.mul_comm b q).trans qb,qb⟩,rfl⟩
  | inr db =>
    obtain ⟨q,eb⟩ := db
    have eq : p*(q*a)=p := (mulAssoc p q a).symm.trans ((congrArg (·*a) eb.symm).trans ((Nat.mul_comm b a).trans e.symm))
    have qa : q*a=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inl ⟨⟨a,q,(Nat.mul_comm a q).trans qa,qa⟩,rfl⟩

theorem primeNatToGeneric (p : Nat) (h : primeNat p) : cleanGenericPrime p := by
  have hp := (primeIff p).mp h
  refine ⟨Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) h.1), hp.not_isUnit, ?_⟩
  intro a b hd
  have law := Peanlib.Checked.nat_prime_dvd_mul.exportedNegative p a b ((nPrimeIff p).mpr h)
  have forward := ((nBiIff (nDvdIff p (a*b)) (nOrIff (nDvdIff p a) (nDvdIff p b))).mp law).mp
  exact forward hd

theorem boundedPrimePowIff (n : Nat) : BoundedPrimePow n ↔ cleanPrimePow n := by
  constructor
  · rintro ⟨p,_,k,_,hp,hk,e⟩
    exact ⟨p,k,primeNatToGeneric p hp,hk,e.symm⟩
  · rintro ⟨p,k,hp,hk,e⟩
    have primeH := (primeIff p).mpr (genericToPrime p hp)
    have hne : p ≠ 1 := Nat.ne_of_gt primeH.1
    have pp := Peanlib.Checked.nat_mul_le_pow.exportedNegative p hne k n
      ((nPowerIff Peanlib.Checked.power_total.exportedNegative p k n).mpr e.symm)
    have hmul := (nleIff (p*k) n).mp pp
    have hpbound : p≤n := Nat.le_trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hk) hmul
    have hkbound : k≤n := Nat.le_trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (Nat.le_of_lt primeH.1)) hmul
    exact ⟨p,hpbound,k,hkbound,primeH,hk,e.symm⟩
end Peanlib.MathlibView


namespace Peanlib.StructuralExtra
theorem exact : ∀ {_x0 : Nat} (_x1 : (¬ (_x0 = (1:Nat)))), ((Peanlib.MathlibView.cleanPrimePow _x0) ↔ (∃ (_u1 : Nat), ((Peanlib.MathlibView.prime _u1) ∧ ((_x0 / (Nat.pow _u1 (Peanlib.FactorizationView.scalarFactor _x0 _u1))) = (1:Nat))))) := by
  intro n h
  have certificate := Peanlib.Structural.original n h
  constructor
  · intro hp
    obtain ⟨p,hp,he⟩ := certificate.mp ((Peanlib.MathlibView.boundedPrimePowIff n).mpr hp)
    refine ⟨p,(Peanlib.MathlibView.primeIff p).mp hp,?_⟩
    rw [Peanlib.FactorizationView.scalarFactorEq]
    exact he
  · rintro ⟨p,hp,he⟩
    apply (Peanlib.MathlibView.boundedPrimePowIff n).mp
    apply certificate.mpr
    refine ⟨p,(Peanlib.MathlibView.primeIff p).mpr hp,?_⟩
    rw [Peanlib.FactorizationView.scalarFactorEq] at he
    exact he
end Peanlib.StructuralExtra
#print axioms Peanlib.StructuralExtra.exact
