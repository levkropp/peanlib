import IntArchPreorder
import Mathlib.Algebra.Order.GroupWithZero.Canonical
namespace Peanlib.CloudSignedWithZero
open Peanlib.IntOrderElim
open Peanlib.CheckedQuad.Difference
local instance (priority:=4000) cleanLT : LT Int := ⟨Int.lt⟩
local instance (priority:=4000) cleanLE : LE Int := ⟨Int.le⟩
private theorem discrete (a b:Int): Int.lt a (Int.add b 1)↔Int.le a b := by
  let A := (reprPair a).1
  let B := (reprPair a).2
  let C := (reprPair b).1
  let D := (reprPair b).2
  have ea:value A B=a := reprEq a
  have eb:value C D=b := reprEq b
  constructor
  · intro h
    apply exactLT h
    intro k e
    have eq : value (A+k.succ) B=value (C+1) D := by
      change a+Int.ofNat k.succ=b+Int.ofNat 1 at e
      rw [←ea,←eb,←pos k.succ,←pos 1,←add,←add,Nat.add_zero,Nat.add_zero] at e
      exact e
    have hnat := (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mp eq
    rw [Nat.add_right_comm A k.succ D] at hnat
    have hh : A+D+k=B+C := Nat.succ.inj hnat
    rw [←ea,←eb]
    exact (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr (Nat.le.intro hh)
  · intro h
    apply exactLE h
    intro k e
    have eq : value (A+k) B=b := by
      change a+Int.ofNat k=b at e
      rw [←ea,←pos k,←add,Nat.add_zero] at e
      exact e
    apply Int.lt_iff_add_one_le.mpr
    change a+Int.ofNat 1≤b+Int.ofNat 1
    rw [←ea,←eq,←pos 1,←add,←add,Nat.add_zero,Nat.add_zero]
    apply (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr
    have z : A+1+B≤(A+k+1)+B := Nat.add_le_add_right (Nat.succ_le_succ (Nat.le_add_right A k)) B
    change A+1+B≤B+(A+k+1)
    rw [Nat.add_comm B (A+k+1)]
    exact z
private def stepOpt : Option Int→Option Int
  | none=>none
  | some a=>some (Int.add a 1)
theorem ltStepIff {x y:Option Int} (hy:y≠none): WithBot.LT x (stepOpt y)↔WithBot.LE x y := by
  cases y with
  | none=>exact False.elim (hy rfl)
  | some b =>
    cases x with
    | none=>exact ⟨fun _=>WithBot.LE.bot_le _,fun _=>WithBot.LT.bot_lt _⟩
    | some a=>
      constructor
      · intro h;cases h with | coe_lt_coe h=>exact WithBot.LE.coe_le_coe ((discrete a b).mp h)
      · intro h;cases h with | coe_le_coe h=>exact WithBot.LT.coe_lt_coe ((discrete a b).mpr h)
private theorem negBound (a:Int): ∃ k:Nat, Int.lt (Int.neg (Int.ofNat k)) a := by
  let A:Nat := (reprPair a).1
  let B:Nat := (reprPair a).2
  have ea:value A B=a := reprEq a
  have h:Int.le (value 0 B) a := by
    rw [←ea];exact (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr (by rw [Nat.zero_add];exact Nat.le_add_right B A)
  apply exactLE h
  intro k e
  refine ⟨B+1,?_⟩
  change value 0 B + Int.ofNat k=a at e
  rw [←pos k,←add,Nat.zero_add,Nat.add_zero] at e
  apply Int.lt_iff_add_one_le.mpr
  change Int.negOfNat (B+1)+Int.ofNat 1≤a
  rw [←negative (B+1),←pos 1,←add,Nat.zero_add,Nat.add_zero,←e]
  -- Cancelling a matching successor in the signed representation leaves -B.
  rw [cancel]
  exact (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr (by rw [Nat.zero_add];exact Nat.le_add_right B k)
theorem existsNeg {x:Option Int} (hx:x≠none): ∃ k:Nat, WithBot.LT (some (Int.neg (Int.ofNat k))) x := by
  cases x with
  | none=>exact False.elim (hx rfl)
  | some a=>
    obtain ⟨k,h⟩:=negBound a
    exact ⟨k,WithBot.LT.coe_lt_coe h⟩
private theorem lowerFrom (a:Int) {k l:Nat} (hk:Int.lt (Int.neg (Int.ofNat k)) a) (h:k≤l) : Int.lt (Int.neg (Int.ofNat l)) a := by
  have hneg : Int.le (Int.neg (Int.ofNat l)) (Int.neg (Int.ofNat k)) := by
    change Int.negOfNat l≤Int.negOfNat k
    rw [←negative l,←negative k]
    exact (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr (by rw [Nat.zero_add,Nat.add_zero];exact h)
  exact @lt_of_le_of_lt Int Peanlib.IntArchimedean.preorderCF _ _ _ hneg hk
theorem existsNegBoth {x y:Option Int} (hx:x≠none) (hy:y≠none): ∃ k:Nat,
    WithBot.LT (some (Int.neg (Int.ofNat k))) x ∧ WithBot.LT (some (Int.neg (Int.ofNat k))) y := by
  cases x with
  | none=>exact False.elim (hx rfl)
  | some a=>
    cases y with
    | none=>exact False.elim (hy rfl)
    | some b=>
      obtain ⟨k,hk⟩:=negBound a
      obtain ⟨l,hl⟩:=negBound b
      refine ⟨k+l,WithBot.LT.coe_lt_coe (lowerFrom a hk (Nat.le_add_right k l)),WithBot.LT.coe_lt_coe (lowerFrom b hl (Nat.le_add_left l k))⟩
end Peanlib.CloudSignedWithZero
#print axioms Peanlib.CloudSignedWithZero.ltStepIff
#print axioms Peanlib.CloudSignedWithZero.existsNeg
#print axioms Peanlib.CloudSignedWithZero.existsNegBoth
