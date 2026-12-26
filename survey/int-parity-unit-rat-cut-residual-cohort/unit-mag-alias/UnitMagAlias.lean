import Replay
import NNRatProductSupport
import Mathlib.Algebra.Group.Int.Units
namespace Peanlib.IntUnitMagAlias
open Peanlib.Compare Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge
set_option linter.auxLemma false

theorem parityNext (k : Nat) : (k%2=0 ∧ k.succ%2=1) ∨ (k%2=1 ∧ k.succ%2=0) := by
  have hp : 0<2 := Nat.succ_pos 1
  have L := Nat.mod_lt k hp
  have E := splitNat hp k
  cases F:k%2 with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    rw [F,Nat.add_zero] at E
    have T : 2*(k.succ/2)+k.succ%2=2*(k/2)+1 :=
      (splitNat hp k.succ).trans (congrArg Nat.succ E.symm)
    exact (splitUnique (Nat.mod_lt _ hp) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) T).2
  | succ r =>
    cases r with
    | zero =>
      right
      refine ⟨rfl,?_⟩
      rw [F] at E
      have T : 2*(k.succ/2)+k.succ%2=2*(k/2).succ+0 :=
        (splitNat hp k.succ).trans ((congrArg Nat.succ E.symm).trans (by rw [Nat.mul_succ,Nat.add_zero]))
      exact (splitUnique (Nat.mod_lt _ hp) hp T).2
    | succ r =>
      rw [F] at L
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) L)

theorem negNatMulNegSucc (a b : Nat) : Int.negOfNat a * Int.negSucc b=Int.ofNat (a*b.succ) := by
  cases a with
  | zero =>
    change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ)
    rw [Nat.zero_mul];rfl
  | succ a => rfl

theorem intPowZero (a:Int) : Int.pow a 0=1 := by cases a <;> rfl

theorem intPowSucc (a:Int) (k:Nat) : Int.pow a k.succ=Int.pow a k*a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if k.succ%2=0 then Int.ofNat (Nat.pow a.succ k.succ) else Int.negOfNat (Nat.pow a.succ k.succ))=(if k%2=0 then Int.ofNat (Nat.pow a.succ k) else Int.negOfNat (Nat.pow a.succ k))*Int.negSucc a
    cases parityNext k with
    | inl e =>
      have H:k.succ%2≠0:=fun h=>Nat.noConfusion (e.2.symm.trans h)
      rw [if_pos e.1,if_neg H];rfl
    | inr e =>
      have H:k%2≠0:=fun h=>Nat.noConfusion (e.1.symm.trans h)
      rw [if_neg H,if_pos e.2,negNatMulNegSucc];rfl

@[instance_reducible] def cleanMonoid : Monoid Int where
  mul := Int.mul
  one := 1
  mul_assoc := intMulAssoc
  one_mul := Int.one_mul
  mul_one := intMulOne
  npow n a := Int.pow a n
  npow_zero := intPowZero
  npow_succ n a := intPowSucc a n

abbrev iUnit (u : Int) := @IsUnit Int cleanMonoid u

theorem natAbs_eq {u : Int} (h : iUnit u) : u.natAbs=1 := by
  obtain ⟨v,e⟩ := h
  have eq : Int.mul u v.inv=1 := (congrArg (fun z : Int => Int.mul z v.inv) e).symm.trans v.val_inv
  have E : u.natAbs*v.inv.natAbs=1 := (absMul u v.inv).symm.trans (congrArg Int.natAbs eq)
  exact Replay.exportedNegative u.natAbs (fun no => no v.inv.natAbs E)
end Peanlib.IntUnitMagAlias
#print axioms Peanlib.IntUnitMagAlias.cleanMonoid
#print axioms Peanlib.IntUnitMagAlias.natAbs_eq
