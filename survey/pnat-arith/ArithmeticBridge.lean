import Bridge
import Lean.Util.CollectAxioms

namespace Peanlib.Compare
def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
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

namespace Peanlib.PNatArithmeticBridge
open Peanlib.PNatGcdBridge
abbrev pr (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, ndvd d n → (d = 1 → False) → d = n
abbrev pPrime (n : PNat) : Prop := Peanlib.MathlibView.prime n.val

open Peanlib.Compare in
theorem primeRealize (n : Nat) : pr n ↔ Peanlib.MathlibView.prime n := by
  have h : pr n ↔ primeNat n := by
    constructor
    · intro e
      refine ⟨e.1, ?_⟩
      intro d hd
      by_cases t : d = 1
      · exact Or.inl t
      · exact Or.inr (e.2 d ((dvdIff _ _).mpr hd) t)
    · intro e
      exact ⟨e.1,fun d hd hn => (e.2 d ((dvdIff _ _).mp hd)).elim (fun e => False.elim (hn e)) id⟩
  exact h.trans (Peanlib.MathlibView.primeIff n)

def pcap (n : Nat) : PNat := Nat.succPNat (Nat.pred n)

def padd (a b : PNat) : PNat :=
  ⟨a.val + b.val, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right _ _)⟩

def psub (a b : PNat) : PNat := pcap (a.val - b.val)

abbrev capRel (n z : Nat) : Prop := (n = 0 → z = 1) ∧ ((0 < n) → z = n)
abbrev subRel (a b z : Nat) : Prop := (b < a → b + z = a) ∧ (a ≤ b → z = 1)
abbrev normalSub (a b z : Nat) : Prop := (b ≤ a → b + z = a) ∧ (a ≤ b → z = 0)

theorem capRealize (n : Nat) : capRel n (pcap n).val := by
  cases n with
  | zero => exact ⟨fun _ => rfl, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n => exact ⟨fun h => False.elim (Nat.noConfusion h),fun _ => rfl⟩

open Peanlib.Compare in
theorem subRealize (a b : PNat) : subRel a.val b.val (psub a b).val := by
  constructor
  · intro h
    have e := addSub (Nat.le_of_lt h)
    have hpos : 0 < a.val - b.val := by
      apply Nat.pos_of_ne_zero
      intro t
      rw [t,Nat.add_zero] at e
      exact Nat.ne_of_lt h e
    exact (congrArg (b.val + ·) ((capRealize (a.val-b.val)).2 hpos)).trans e
  · intro h
    exact (capRealize (a.val-b.val)).1 (subZero h)

open Peanlib.Compare in
theorem normalSubRealize (a b : Nat) : normalSub a b (a-b) := ⟨addSub,subZero⟩

-- Positive remainder convention: when the ordinary remainder is zero,
-- keep the whole positive modulus and reduce the quotient by one.
def pmod (a b : PNat) : PNat := PNat.mod a b

def pdiv (a b : PNat) : Nat := PNat.div a b

abbrev positiveDiv (a b q r : Nat) : Prop := 0 < r ∧ r ≤ b ∧ b*q+r=a

open Peanlib.Compare in
theorem divRealize (a b : PNat) : positiveDiv a.val b.val (pdiv a b) (pmod a b).val := by
  have e := splitNat b.2 a.val
  have hi := Nat.mod_lt a.val b.2
  change b.val * (a.val / b.val) + a.val % b.val = a.val at e
  change a.val % b.val < b.val at hi
  unfold pmod pdiv PNat.mod PNat.div PNat.modDiv
  generalize hr : a.val % b.val = r at e hi ⊢
  cases r with
  | zero =>
    generalize hq : a.val / b.val = q at e ⊢
    cases q with
    | zero =>
      have z : 0 = a.val := e
      exact False.elim (Nat.not_lt_zero _ (Eq.mpr (congrArg (fun t : Nat => 0 < t) z) a.2))
    | succ q =>
      rw [Nat.add_zero,Nat.mul_succ] at e
      exact ⟨b.2,Nat.le_refl _,e⟩
  | succ r => exact ⟨Nat.succ_pos _,Nat.le_of_lt hi,e⟩

end Peanlib.PNatArithmeticBridge

open Lean in
run_cmd do
  let env ← getEnv
  for (n,d) in env.constants.map₂.toList do
    if (Name.isPrefixOf `Peanlib.PNatArithmeticBridge n || Name.isPrefixOf `Peanlib.MathlibView n) && d.isTheorem then
      let deps ← collectAxioms n
      unless deps.isEmpty do throwError "unexpected bridge axiom in {n} = {deps}"