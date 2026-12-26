import FinSumClean
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Defs
namespace Peanlib.ListUnitShape
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
def unit (_:Nat) : Nat := 1
theorem unitIdentity (cert:FinSumClean.Cert) (n:Nat) : tally unit n=n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (sumAppend cert) unit n
  intro a ha
  apply ha
  intro b t
  apply tableExists (sumAppend cert) (tally unit) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (sumAppend cert) (fun j=>j) (n+1)
  intro g hg
  apply hg
  intro h w
  have s : Steps a b g h n := by
    intro j x y hj hx hy
    have ex := cellUnique hx (t j hj)
    have ey := cellUnique hy (w j ((nLtIff _ _).mpr (Nat.lt_trans ((nLtIff _ _).mp hj) (Nat.lt_succ_self n))))
    rw [ex,ey]
    exact w (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hj)))
  have rel : Relation a b a b n n 0 := by
    intro j x y hj hx hy no'
    have e := cellUnique hx hy
    apply no'
    · intro _
      exact e
    · intro _
      exact e
  exact deltaLaw cert a b c d a b g h n n 0 (stepsCode unit t u) s
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) rel
    n n (tally unit n) ((nLeIff _ _).mpr (Nat.le_refl n))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun same _=>no (same ((nLeIff _ _).mpr (Nat.le_refl n))))
theorem iterateShape {α:Type u} (f:α→α) (a:α) (n:Nat) : (List.iterate f a n).length=tally unit n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (f a))
theorem accumShape {α:Type u} {β:Type v} {γ:Type w} (f:α→β→β×γ) (l:List α) (s:β) :
    (List.mapAccumr f l s).2.length=tally unit l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem succMin (a b:Nat) : min (a+1) (b+1) = min a b+1 := by
  change (if a+1≤b+1 then a+1 else b+1)=(if a≤b then a else b)+1
  by_cases h:a≤b
  · rw [if_pos h,if_pos (Nat.succ_le_succ h)]
  · rw [if_neg h,if_neg (fun he=>h (Nat.le_of_succ_le_succ he))]
theorem accum2Shape {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (f:α→β→γ→γ×δ) (l:List α) (r:List β) (s:γ) :
    (List.mapAccumr₂ f l r s).2.length=tally unit (min l.length r.length) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      change (List.mapAccumr₂ f l r s).2.length+1=tally unit (min (l.length+1) (r.length+1))
      rw [succMin]
      exact congrArg Nat.succ (ih r)
theorem iterateLength (cert:FinSumClean.Cert) {α:Type u} (f:α→α) (a:α) (n:Nat) : (List.iterate f a n).length=n :=
  (iterateShape f a n).trans (unitIdentity cert n)
theorem accumLength (cert:FinSumClean.Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α→β→β×γ) (l:List α) (s:β) :
    (List.mapAccumr f l s).2.length=l.length := (accumShape f l s).trans (unitIdentity cert l.length)
theorem accum2Length (cert:FinSumClean.Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (f:α→β→γ→γ×δ) (l:List α) (r:List β) (s:γ) :
    (List.mapAccumr₂ f l r s).2.length=min l.length r.length := (accum2Shape f l r s).trans (unitIdentity cert _)
end Peanlib.ListUnitShape
#print axioms Peanlib.ListUnitShape.unitIdentity
#print axioms Peanlib.ListUnitShape.iterateShape
#print axioms Peanlib.ListUnitShape.accumShape
#print axioms Peanlib.ListUnitShape.accum2Shape
#print axioms Peanlib.ListUnitShape.iterateLength
#print axioms Peanlib.ListUnitShape.accumLength
#print axioms Peanlib.ListUnitShape.accum2Length

#print axioms Peanlib.ListUnitShape.succMin
