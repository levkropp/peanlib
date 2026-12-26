import FinSumClean
import ListEraseIndex
import ListUnitShape
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.OffDiag
import Mathlib.Data.List.Infix
import Mathlib.Data.List.SplitLengths
namespace Peanlib.ListProductShape
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
theorem constantTally (cert:FinSumClean.Cert) (m n:Nat) : tally (fun _=>m) n=n*m := by
  apply Decidable.byContradiction
  intro no
  let F:Nat→Nat := fun _=>m
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b t
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (sumAppend cert) (fun j=>j*m) (n+1)
  intro g hg
  apply hg
  intro h w
  have st : Steps a b g h n := by
    intro j x y hj hx hy
    have ex := cellUnique hx (t j hj)
    have ey := cellUnique hy (w j ((nLtIff _ _).mpr (Nat.lt_trans ((nLtIff _ _).mp hj) (Nat.lt_succ_self n))))
    rw [ex,ey,←Nat.succ_mul]
    exact w (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hj)))
  have ini : Cell g h 0 0 := Eq.mp (congrArg (Cell g h 0) (Nat.zero_mul m)) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
  have rel : Relation a b a b n n 0 := by
    intro j x y hj hx hy no'
    have e := cellUnique hx hy
    exact no' (fun _=>e) (fun _=>e)
  exact deltaLaw cert a b c d a b g h n n 0 (stepsCode F t u) st
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) ini rel n _ _ ((nLeIff _ _).mpr (Nat.le_refl n))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun same _=>no (same ((nLeIff _ _).mpr (Nat.le_refl n))))
theorem mapLength {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem appendLength {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem flatShape {α:Type u} {β:Type v} (l:List α) (f:α→List β) (m:Nat) (h:∀ a∈l,(f a).length=m) :
    (l.flatMap f).length=tally (fun _=>m) l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a++l.flatMap f).length=tally (fun _=>m) (l.length+1)
    rw [appendLength,h a (.head _),ih (fun b hb=>h b (.tail _ hb))]
    exact Nat.add_comm _ _
theorem productLength (cert:FinSumClean.Cert) {α:Type u} {β:Type v} (l:List α) (r:List β) :
    (l.product r).length=l.length*r.length :=
  (flatShape l (fun a=>r.map (Prod.mk a)) r.length (fun _a _=>mapLength _ r)).trans (constantTally cert r.length l.length)
theorem zipLength {α:Type u} (l:List α) (i:Nat) : (l.zipIdx i).length=l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ (ih (i+1))
theorem zipBound {α:Type u} (l:List α) (i:Nat) (p:α×Nat) (hp:p∈l.zipIdx i) : p.2 < i+l.length := by
  induction l generalizing i with
  | nil => cases hp
  | cons a l ih =>
    cases hp with
    | head => exact Nat.lt_succ_of_le (Nat.le_add_right i l.length)
    | tail _ hp =>
      have h := ih (i+1) hp
      rw [Nat.succ_add] at h
      exact h
theorem erasePred (cert:FinSumClean.Cert) {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) :
    (l.eraseIdx i).length=l.length-1 := by
  have h := Peanlib.ListEraseIndex.eraseLength cert l i hi
  have e := congrArg (fun z=>z-1) h
  change ((l.eraseIdx i).length+1)-1=l.length-1 at e
  rw [Nat.succ_sub_succ] at e
  exact e
theorem offDiagLength (cert:FinSumClean.Cert) {α:Type u} (l:List α) :
    l.offDiag.length=l.length*(l.length-1) := by
  let f : α×Nat→List (α×α) := fun p=>(l.eraseIdx p.2).map (Prod.mk p.1)
  have h : ∀ p∈l.zipIdx 0,(f p).length=l.length-1 := by
    intro p hp
    have hb := zipBound l 0 p hp
    rw [Nat.zero_add] at hb
    exact (mapLength _ _).trans (erasePred cert l p.2 hb)
  change ((l.zipIdx 0).flatMap f).length=_
  exact (flatShape (l.zipIdx 0) f (l.length-1) h).trans ((constantTally cert _ _).trans (congrArg (fun z=>z*(l.length-1)) (zipLength l 0)))
theorem undo (x z:Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
theorem oneMul (n:Nat) : 1*n=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
theorem squareSub (n:Nat) : n*(n-1)=Nat.pow n 2-n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (n+1)*n=Nat.pow (n+1) 2-(n+1)
    have h : (n+1)+(n+1)*n=Nat.pow (n+1) 2 := by
      change (n+1)+(n+1)*n=1*(n+1)*(n+1)
      rw [Nat.add_comm,oneMul]
      rfl
    exact (undo (n+1) ((n+1)*n)).symm.trans (congrArg (fun z=>z-(n+1)) h)
theorem offDiagSquare (cert:FinSumClean.Cert) {α:Type u} (l:List α) :
    l.offDiag.length=Nat.pow l.length 2-l.length := (offDiagLength cert l).trans (squareSub l.length)
theorem tailsShape {α:Type u} (l:List α) : l.tails.length=tally Peanlib.ListUnitShape.unit (l.length+1) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem initsShape {α:Type u} (l:List α) : l.inits.length=tally Peanlib.ListUnitShape.unit (l.length+1) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ((mapLength _ _).trans ih)
theorem splitShape {α:Type u} (l:List α) (sz:List Nat) : (sz.splitLengths l).length=tally Peanlib.ListUnitShape.unit sz.length := by
  induction sz generalizing l with
  | nil => rfl
  | cons n sz ih => exact congrArg Nat.succ (ih (l.splitAt n).2)
theorem tailsLength (cert:FinSumClean.Cert) {α:Type u} (l:List α) : l.tails.length=l.length+1 :=
  (tailsShape l).trans (Peanlib.ListUnitShape.unitIdentity cert _)
theorem initsLength (cert:FinSumClean.Cert) {α:Type u} (l:List α) : l.inits.length=l.length+1 :=
  (initsShape l).trans (Peanlib.ListUnitShape.unitIdentity cert _)
theorem splitLength (cert:FinSumClean.Cert) {α:Type u} (l:List α) (sz:List Nat) : (sz.splitLengths l).length=sz.length :=
  (splitShape l sz).trans (Peanlib.ListUnitShape.unitIdentity cert _)
end Peanlib.ListProductShape
#print axioms Peanlib.ListProductShape.constantTally
#print axioms Peanlib.ListProductShape.mapLength
#print axioms Peanlib.ListProductShape.appendLength
#print axioms Peanlib.ListProductShape.flatShape
#print axioms Peanlib.ListProductShape.productLength
#print axioms Peanlib.ListProductShape.zipLength
#print axioms Peanlib.ListProductShape.zipBound
#print axioms Peanlib.ListProductShape.erasePred
#print axioms Peanlib.ListProductShape.offDiagLength
#print axioms Peanlib.ListProductShape.undo
#print axioms Peanlib.ListProductShape.squareSub
#print axioms Peanlib.ListProductShape.offDiagSquare
#print axioms Peanlib.ListProductShape.tailsShape
#print axioms Peanlib.ListProductShape.initsShape
#print axioms Peanlib.ListProductShape.splitShape
#print axioms Peanlib.ListProductShape.tailsLength
#print axioms Peanlib.ListProductShape.initsLength
#print axioms Peanlib.ListProductShape.splitLength


#print axioms Peanlib.ListProductShape.oneMul


