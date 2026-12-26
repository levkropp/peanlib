import Exact
import Mathlib.Data.Int.SuccPred
namespace Peanlib.IntArchimedean
open Peanlib.IntOrderElim
set_option linter.unusedSimpArgs false
open Peanlib.CheckedQuad.Difference
private theorem cancelRightLE (a b c:Nat) (h:a+c≤b+c) : a≤b := by
  induction c with
  | zero=>exact h
  | succ c ih=>exact ih (Nat.le_of_succ_le_succ h)
private theorem succVal (a b:Nat) : Int.succ (value a b)=value (a+1) b := by
  change value a b+Int.ofNat 1=value (a+1) b
  rw [← pos 1,← add,Nat.add_zero]
  rfl
private theorem predVal (a b:Nat) : Int.pred (value a b)=value a (b+1) := by
  change value a b+Int.negSucc 0=value a (b+1)
  rw [← neg 0,← add,Nat.add_zero]
private theorem pairLtVal (a b c d:Nat) : Int.lt (value a b) (value c d) ↔ a+d<b+c := by
  constructor
  · intro h
    have hs:=Int.add_one_le_of_lt h
    change Int.succ (value a b)≤value c d at hs
    rw [succVal] at hs
    have hn := (Peanlib.CheckedQuad.Difference.le (a+1) b c d).mp hs
    rw [Nat.add_right_comm a 1 d] at hn
    exact hn
  · intro h
    apply Int.lt_iff_add_one_le.mpr
    change Int.succ (value a b)≤value c d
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
private theorem ltSucc (x:Int) : Int.lt x (Int.succ x) := by
  have H : Int.lt (value (reprPair x).1 (reprPair x).2) (Int.succ (value (reprPair x).1 (reprPair x).2)) := by
    rw [succVal]
    apply (pairLtVal _ _ _ _).mpr
    rw [Nat.add_comm (reprPair x).2 ((reprPair x).1+1),Nat.add_right_comm (reprPair x).1 1 (reprPair x).2]
    exact Nat.lt_succ_self _
  rwa [reprEq] at H
private theorem predLt (x:Int) : Int.lt (Int.pred x) x := by
  have H : Int.lt (Int.pred (value (reprPair x).1 (reprPair x).2)) (value (reprPair x).1 (reprPair x).2) := by
    rw [predVal]
    apply (pairLtVal _ _ _ _).mpr
    rw [Nat.add_comm ((reprPair x).2+1) (reprPair x).1]
    exact Nat.lt_succ_self _
  rwa [reprEq] at H
private theorem lePredOfLt (x y:Int) (h:Int.lt x y) : Int.le x (Int.pred y) := by
  have H := (pairLT x y).mp h
  have G : Int.le (value (reprPair x).1 (reprPair x).2)
       (Int.pred (value (reprPair y).1 (reprPair y).2)) := by
    rw [predVal]
    exact (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr H
  rwa [reprEq,reprEq] at G
@[instance_reducible] def succOrderCF : @SuccOrder Int preorderCF where
  succ := Int.succ
  le_succ := fun x => ((cleanLtNotGe x (Int.succ x)).mp (ltSucc x)).1
  max_of_succ_le := fun h => False.elim (((cleanLtNotGe _ _).mp (ltSucc _)).2 h)
  succ_le_of_lt := Int.add_one_le_of_lt
@[instance_reducible] def predOrderCF : @PredOrder Int preorderCF where
  pred := Int.pred
  pred_le := fun x => ((cleanLtNotGe (Int.pred x) x).mp (predLt x)).1
  min_of_le_pred := fun h => False.elim (((cleanLtNotGe _ _).mp (predLt _)).2 h)
  le_pred_of_lt := lePredOfLt _ _
private theorem iterateStep (f:Int→Int) (n:Nat) (x:Int) : Nat.iterate f n.succ x = f (Nat.iterate f n x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)
theorem iterSuccVal (a b n:Nat) : Nat.iterate Int.succ n (value a b)=value (a+n) b := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterateStep,ih,succVal];rfl
theorem iterPredVal (a b n:Nat) : Nat.iterate Int.pred n (value a b)=value a (b+n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterateStep,ih,predVal];rfl
private theorem reachGap (a b c d:Nat) (h:Int.le (value a b) (value c d)) :
    ∃ n:Nat,(a+n)+d=b+c := by
  obtain ⟨n,e⟩:=gapLE a b c d h
  refine ⟨n, (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mp ?_⟩
  change value a b+Int.ofNat n=value c d at e
  rw [← pos n,← add,Nat.add_zero] at e
  exact e
theorem succArch : @IsSuccArchimedean Int preorderCF succOrderCF := by
  refine @IsSuccArchimedean.mk Int preorderCF succOrderCF ?_
  intro x y h
  obtain ⟨n,e⟩:=reachGap (reprPair x).1 (reprPair x).2 (reprPair y).1 (reprPair y).2
    (by rw [reprEq,reprEq]; exact h)
  refine ⟨n,?_⟩
  change Nat.iterate Int.succ n x=y
  have H := iterSuccVal (reprPair x).1 (reprPair x).2 n
  rw [reprEq] at H
  have eqv := (Peanlib.CheckedQuad.Difference.eq ((reprPair x).1+n) (reprPair x).2 (reprPair y).1 (reprPair y).2).mpr e
  rw [reprEq] at eqv
  exact H.trans eqv
theorem predArch : @IsPredArchimedean Int preorderCF predOrderCF := by
  refine @IsPredArchimedean.mk Int preorderCF predOrderCF ?_
  intro x y h
  obtain ⟨n,e⟩:=reachGap (reprPair x).1 (reprPair x).2 (reprPair y).1 (reprPair y).2
    (by rw [reprEq,reprEq]; exact h)
  refine ⟨n,?_⟩
  change Nat.iterate Int.pred n y=x
  have H := iterPredVal (reprPair y).1 (reprPair y).2 n
  rw [reprEq] at H
  have e' : (reprPair y).1+(reprPair x).2=((reprPair y).2+n)+(reprPair x).1 := by
    calc
      (reprPair y).1+(reprPair x).2=(reprPair x).2+(reprPair y).1 := Nat.add_comm _ _
      _ = ((reprPair x).1+n)+(reprPair y).2 := e.symm
      _ = ((reprPair y).2+n)+(reprPair x).1 := by
        rw [Nat.add_comm ((reprPair x).1+n) (reprPair y).2,Nat.add_comm (reprPair x).1 n,Nat.add_assoc]
  have eqv := (Peanlib.CheckedQuad.Difference.eq (reprPair y).1 ((reprPair y).2+n) (reprPair x).1 (reprPair x).2).mpr e'
  rw [reprEq] at eqv
  exact H.trans eqv
end Peanlib.IntArchimedean
#print axioms Peanlib.IntArchimedean.preorderCF
#print axioms Peanlib.IntArchimedean.succOrderCF
#print axioms Peanlib.IntArchimedean.predOrderCF
#print axioms Peanlib.IntArchimedean.succArch
#print axioms Peanlib.IntArchimedean.predArch
#print axioms Peanlib.IntArchimedean.cancelRightLE
#print axioms Peanlib.IntArchimedean.succVal
#print axioms Peanlib.IntArchimedean.predVal
#print axioms Peanlib.IntArchimedean.pairLtVal
#print axioms Peanlib.IntArchimedean.pairLE
#print axioms Peanlib.IntArchimedean.pairLT
#print axioms Peanlib.IntArchimedean.crossTrans
#print axioms Peanlib.IntArchimedean.cleanLeRefl
#print axioms Peanlib.IntArchimedean.cleanLeTrans
#print axioms Peanlib.IntArchimedean.cleanLtNotGe
#print axioms Peanlib.IntArchimedean.ltSucc
#print axioms Peanlib.IntArchimedean.predLt
#print axioms Peanlib.IntArchimedean.lePredOfLt
#print axioms Peanlib.IntArchimedean.iterateStep
#print axioms Peanlib.IntArchimedean.iterSuccVal
#print axioms Peanlib.IntArchimedean.iterPredVal
#print axioms Peanlib.IntArchimedean.reachGap
