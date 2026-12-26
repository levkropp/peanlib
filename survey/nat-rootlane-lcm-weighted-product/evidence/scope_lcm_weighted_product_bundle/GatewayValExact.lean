import GatewayVal
import Mathlib.Data.Nat.Factorization.Defs
import Lean.Util.CollectAxioms
-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace Peanlib.LcmProductMathlibView
open Peanlib.LcmProductCompare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.LcmProductCompare.mulAssoc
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

end Peanlib.LcmProductMathlibView

namespace Peanlib.LcmProductFactorizationView
open Peanlib.LcmProductCompare Peanlib.LcmProductValuationView

def primeDecision (p : Nat) : Decidable (Peanlib.LcmProductMathlibView.prime p) :=
  @decidable_of_iff' _ _ ((Peanlib.LcmProductMathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (Peanlib.LcmProductMathlibView.prime p) (primeDecision p) (Peanlib.LcmProductValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = Peanlib.LcmProductValuationView.scalarFactor n p := by
  cases Peanlib.LcmProductValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor Peanlib.LcmProductValuationView.scalarFactor
    rw [if_pos ((Peanlib.LcmProductMathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor Peanlib.LcmProductValuationView.scalarFactor
    rw [if_neg (fun hp => h ((Peanlib.LcmProductMathlibView.primeIff p).mpr hp)), if_neg h]

def rawScalar (n p : Nat) : Nat := Nat.factorization n p

end Peanlib.LcmProductFactorizationView
#print axioms Peanlib.LcmProductFactorizationView.scalarFactor
#print axioms Peanlib.LcmProductFactorizationView.scalarFactorEq
open Lean in
run_cmd do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.LcmProductFactorizationView.rawScalar) (mkConst `Peanlib.LcmProductFactorizationView.scalarFactor) | throwError "scalar factorization not kernel-defeq"
  let raw ← collectAxioms `Peanlib.LcmProductFactorizationView.rawScalar
  let clean ← collectAxioms `Peanlib.LcmProductFactorizationView.scalarFactor
  unless clean.isEmpty do throwError "clean scalar factor axioms "
  IO.println ((toJson (raw.toList.map Name.toString,clean.toList.map Name.toString)).compress)
