import Exact
import Mathlib.Order.Monotone.Basic
namespace Peanlib.IntArchimedean
open Peanlib.IntOrderElim
set_option linter.unusedSimpArgs false
open Peanlib.CheckedQuad.Difference
private theorem cancelRightLE (a b c:Nat) (h:a+c≤b+c) : a≤b := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact ih (Nat.le_of_succ_le_succ h)
private theorem succVal (a b:Nat) : (value a b+Int.ofNat 1)=value (a+1) b := by
  change value a b+Int.ofNat 1=value (a+1) b
  rw [← pos 1,← add,Nat.add_zero]
  rfl
private theorem predVal (a b:Nat) : (value a b+Int.negSucc 0)=value a (b+1) := by
  change value a b+Int.negSucc 0=value a (b+1)
  rw [← neg 0,← add,Nat.add_zero]
private theorem pairLtVal (a b c d:Nat) : Int.lt (value a b) (value c d) ↔ a+d<b+c := by
  constructor
  · intro h
    have hs:=Int.add_one_le_of_lt h
    change (value a b+Int.ofNat 1)≤value c d at hs
    rw [succVal] at hs
    have hn := (Peanlib.CheckedQuad.Difference.le (a+1) b c d).mp hs
    rw [Nat.add_right_comm a 1 d] at hn
    exact hn
  · intro h
    apply Int.lt_iff_add_one_le.mpr
    change (value a b+Int.ofNat 1)≤value c d
    rw [succVal]
    apply (Peanlib.CheckedQuad.Difference.le (a+1) b c d).mpr
    rw [Nat.add_right_comm a 1 d]; exact h
private theorem pairLE (x y:Int) : Int.le x y ↔ (reprPair x).1+(reprPair y).2≤(reprPair x).2+(reprPair y).1 := by
  have e:=Peanlib.CheckedQuad.Difference.le (reprPair x).1 (reprPair x).2 (reprPair y).1 (reprPair y).2
  rw [reprEq,reprEq] at e
  exact e
private theorem pairLT (x y:Int) : Int.lt x y ↔ (reprPair x).1+(reprPair y).2<(reprPair x).2+(reprPair y).1 := by
  have e:=pairLtVal (reprPair x).1 (reprPair x).2 (reprPair y).1 (reprPair y).2
  rw [reprEq,reprEq] at e
  exact e
private theorem fourRotate (a b c d:Nat) : (a+b)+(c+d)=(a+d)+(b+c) :=
  calc
    (a+b)+(c+d) = a+(b+(c+d)) := Nat.add_assoc _ _ _
    _ = a+(b+(d+c)) := congrArg (fun x=>a+(b+x)) (Nat.add_comm c d)
    _ = a+((b+d)+c) := congrArg (fun x=>a+x) (Nat.add_assoc b d c).symm
    _ = a+((d+b)+c) := congrArg (fun x=>a+(x+c)) (Nat.add_comm b d)
    _ = a+(d+(b+c)) := congrArg (fun x=>a+x) (Nat.add_assoc d b c)
    _ = (a+d)+(b+c) := (Nat.add_assoc a d (b+c)).symm
private theorem crossTrans (a b c d e f:Nat) (h:a+d≤b+c) (k:c+f≤d+e) : a+f≤b+e := by
  apply cancelRightLE (c:=c+d)
  have H := Nat.add_le_add h k
  have A:(a+d)+(c+f)=(a+f)+(c+d) := (fourRotate a d c f).trans (congrArg (fun x=>(a+f)+x) (Nat.add_comm d c))
  have B:(b+c)+(d+e)=(b+e)+(c+d) := fourRotate b c d e
  rw [A,B] at H
  exact H
private theorem cleanLeRefl (x:Int) : Int.le x x :=
  (pairLE x x).mpr ((Nat.add_comm _ _) ▸ Nat.le_refl _)
private theorem cleanLeTrans (x y z:Int) (h:Int.le x y) (k:Int.le y z) : Int.le x z :=
  (pairLE x z).mpr (crossTrans _ _ _ _ _ _ ((pairLE x y).mp h) ((pairLE y z).mp k))
private theorem cleanLtNotGe (x y:Int) : Int.lt x y ↔ Int.le x y ∧ ¬Int.le y x := by
  constructor
  · intro h
    have hn := (pairLT x y).mp h
    refine ⟨(pairLE x y).mpr (Nat.le_of_lt hn),?_⟩
    intro rev
    have r := (pairLE y x).mp rev
    rw [Nat.add_comm (reprPair y).1 (reprPair x).2,Nat.add_comm (reprPair y).2 (reprPair x).1] at r
    exact Nat.not_le_of_gt hn r
  · intro h
    apply (pairLT x y).mpr
    apply Nat.lt_of_not_ge
    intro rev
    apply h.2
    apply (pairLE y x).mpr
    rw [Nat.add_comm (reprPair y).1 (reprPair x).2,Nat.add_comm (reprPair y).2 (reprPair x).1]
    exact rev
@[instance_reducible] def preorderCF : Preorder Int where
  le := Int.le
  lt := Int.lt
  le_refl := cleanLeRefl
  le_trans := cleanLeTrans
  lt_iff_le_not_ge := cleanLtNotGe
end Peanlib.IntArchimedean
#print axioms Peanlib.IntArchimedean.preorderCF
