import nat_exists_infinite_primes
import GraphHost
import Mathlib.Data.Nat.PrimeFin
namespace Peanlib.Compare
def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
theorem nPrimeIff (n : Nat) :
    ((nle 2 n → (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n) → False) → False) ↔
      primeNat n :=
  nAndIff (nltIff 1 n) (forall_congr' fun d : Nat =>
    imp_congr (nDvdIff d n) (nOrIff Iff.rfl Iff.rfl))
end Peanlib.Compare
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
namespace Peanlib.CloudPrimeBdd
open Peanlib.Compare
local instance cleanNatPre : Preorder Nat where
  le := Nat.le
  lt := Nat.lt
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ => Nat.le_trans
  lt_iff_le_not_ge := fun _ _=>Nat.lt_iff_le_and_not_ge
theorem notBdd : ¬BddAbove {p:Nat | Peanlib.MathlibView.prime p} := by
  intro h
  obtain ⟨b,hb⟩:=h
  apply Replay.exportedNegative (b+1)
  intro p hp
  apply hp
  intro hle hprime
  have pp:= (Peanlib.MathlibView.primeIff p).mp ((nPrimeIff p).mp hprime)
  have hh: p≤b:=hb pp
  exact Nat.not_succ_le_self b (Nat.le_trans ((nleIff (b+1) p).mp hle) hh)
private theorem boundFin (n:Nat) (f:Fin n→Nat) : ∃ b:Nat,∀ i:Fin n,f i≤b := by
  induction n with
  | zero=>exact ⟨0,fun i=>Fin.elim0 i⟩
  | succ k ih=>
    obtain ⟨b,hb⟩:=ih (fun i=>f i.succ)
    refine ⟨f ⟨0,Nat.zero_lt_succ k⟩+b,?_⟩
    intro i
    rcases i with ⟨v,hv⟩
    cases v with
    | zero => exact Nat.le_add_right _ _
    | succ j =>
      exact Nat.le_trans (hb ⟨j,Nat.le_of_succ_le_succ hv⟩) (Nat.le_add_left _ _)
theorem infinitePred : {p:Nat | Peanlib.MathlibView.prime p}.Infinite := by
  intro hfin
  cases hfin with
  | @intro n e =>
    obtain ⟨b,hb⟩:=boundFin n (fun i=>(e.invFun i).val)
    apply notBdd
    refine ⟨b,?_⟩
    intro p hp
    have h:=hb (e.toFun ⟨p,hp⟩)
    have er:=e.left_inv ⟨p,hp⟩
    rw [er] at h
    exact h
theorem infiniteType : Infinite {p:Nat // Peanlib.MathlibView.prime p} := ⟨infinitePred⟩
end Peanlib.CloudPrimeBdd
