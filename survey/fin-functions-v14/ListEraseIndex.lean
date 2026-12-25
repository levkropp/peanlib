import FinSumClean
import Mathlib.Data.List.Basic
namespace Peanlib.ListEraseIndex
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
def keep (cut j:Nat) : Nat := if j=cut then 0 else 1
theorem tallyHead (F:Nat→Nat) (n:Nat) : tally F (n+1)=F 0+tally (fun j=>F (j+1)) n := by
  induction n with
  | zero => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
  | succ n ih => exact (congrArg (fun z=>z+F (n+1)) ih).trans (Nat.add_assoc _ _ _)
theorem tallyCongr (F G:Nat→Nat) (n:Nat) (h:∀ j<n,F j=G j) : tally F n=tally G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ Nat.add (ih (fun j hj=>h j (Nat.lt_trans hj (Nat.lt_succ_self n)))) (h n (Nat.lt_succ_self n))
theorem ones (n:Nat) : tally (fun _=>1) n=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
theorem keepZeroShift (j:Nat) : keep 0 (j+1)=1 := if_neg (Nat.succ_ne_zero j)
theorem keepSuccShift (i j:Nat) : keep (i+1) (j+1)=keep i j := by
  unfold keep
  by_cases h:j=i
  · rw [if_pos h,if_pos (congrArg Nat.succ h)]
  · rw [if_neg h,if_neg (fun e=>h (Nat.succ.inj e))]
theorem shape {α:Type u} (l:List α) (i:Nat) : (l.eraseIdx i).length=tally (keep i) l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero =>
      change l.length=tally (keep 0) (l.length+1)
      symm
      exact (tallyHead (keep 0) l.length).trans (by
        have h := tallyCongr (fun j=>keep 0 (j+1)) (fun _=>1) l.length (fun j _=>keepZeroShift j)
        change 0+tally (fun j=>keep 0 (j+1)) l.length=l.length
        exact (Nat.zero_add _).trans (h.trans (ones _)))
    | succ i =>
      change (l.eraseIdx i).length+1=tally (keep (i+1)) (l.length+1)
      rw [ih,tallyHead]
      have h0 : keep (i+1) 0=1 := if_neg (fun e=>Nat.succ_ne_zero i e.symm)
      have h1 := tallyCongr (fun j=>keep (i+1) (j+1)) (keep i) l.length (fun j _=>keepSuccShift i j)
      rw [h0,h1]
      exact Nat.add_comm _ _
theorem relationCode {n i a b e f:Nat}
    (t:Table a b n (fun _=>1)) (u:Table e f n (keep i)) :
    Relation a b e f n i 1 := by
  intro j x y hj hx hy no
  have ex := cellUnique hx (t j hj)
  have ey := cellUnique hy (u j hj)
  apply no
  · intro he
    have ey' := ey.trans (if_pos he)
    exact ex.trans (congrArg (fun z=>z+1) ey'.symm)
  · intro he
    exact ex.trans (ey.trans (if_neg he)).symm
theorem tallyErase (cert:FinSumClean.Cert) (i n:Nat) (hi:i<n) : tally (keep i) n+1=n := by
  apply Decidable.byContradiction
  intro no
  let F : Nat→Nat := fun _=>1
  let G := keep i
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b t
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (sumAppend cert) G n
  intro e he
  apply he
  intro f v
  apply tableExists (sumAppend cert) (tally G) (n+1)
  intro g hg
  apply hg
  intro h w
  exact deltaLaw cert a b c d e f g h n i 1 (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (relationCode t v)
    n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun _ changed=>no ((changed ((nLtIff _ _).mpr hi)).symm.trans (ones n)))
theorem eraseLength (cert:FinSumClean.Cert) {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) :
    (l.eraseIdx i).length+1=l.length :=
  (congrArg Nat.succ (shape l i)).trans (tallyErase cert i l.length hi)
end Peanlib.ListEraseIndex
#print axioms Peanlib.ListEraseIndex.tallyHead
#print axioms Peanlib.ListEraseIndex.tallyCongr
#print axioms Peanlib.ListEraseIndex.ones
#print axioms Peanlib.ListEraseIndex.keepZeroShift
#print axioms Peanlib.ListEraseIndex.keepSuccShift
#print axioms Peanlib.ListEraseIndex.shape
#print axioms Peanlib.ListEraseIndex.relationCode
#print axioms Peanlib.ListEraseIndex.tallyErase
#print axioms Peanlib.ListEraseIndex.eraseLength
