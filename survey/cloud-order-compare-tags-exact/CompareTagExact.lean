import Arithmetic
import Mathlib.Order.Compare
namespace Peanlib.CompareTagExact
private abbrev A := Replay.arithmetic
private def code : Ordering → Nat | .lt => 0 | .eq => 1 | .gt => 2
private theorem codeInj {x y : Ordering} (h : code x=code y) : x=y := by cases x <;> cases y <;> first | rfl | contradiction
private theorem complement (o : Ordering) : code o+code o.swap=2 := by cases o <;> rfl
private def bit (P : Prop) [Decidable P] : Nat := if P then 1 else 0
private theorem ltGraph {α : Type u} [Preorder α] [DecidableLT α] (x y : α) :
    code (cmp x y)+bit (x<y)=1+bit (y<x) := by
  by_cases h : x<y
  · have k : ¬ y<x := lt_asymm h
    rw [cmp,cmpUsing,bit,bit,if_pos h,if_pos h,if_neg k]; rfl
  · by_cases k : y<x
    · rw [cmp,cmpUsing,bit,bit,if_neg h,if_neg h,if_pos k,if_pos k]; rfl
    · rw [cmp,cmpUsing,bit,bit,if_neg h,if_neg h,if_neg k,if_neg k]; rfl
private theorem leGraph {α : Type u} [LE α] [@Std.Total α (· ≤ ·)] [DecidableLE α] (x y : α) :
    code (cmpLE x y)+bit (x≤y)=1+bit (y≤x) := by
  by_cases h : x≤y
  · by_cases k : y≤x
    · rw [cmpLE,bit,bit,if_pos h,if_pos h,if_pos k,if_pos k]; rfl
    · rw [cmpLE,bit,bit,if_pos h,if_pos h,if_neg k,if_neg k]; rfl
  · have k : y≤x := (total_of (·≤·) x y).elim (fun hx => False.elim (h hx)) id
    rw [cmpLE,bit,bit,if_neg h,if_neg h,if_pos k]; rfl

theorem swapEqCF {o o' : Ordering} : o.swap = o' ↔ o = o'.swap := by
  constructor
  · intro h; exact codeInj (A.2.1 (code o) (code o.swap) (code o') (code o'.swap) (complement o) (complement o') (congrArg code h))
  · intro h; exact codeInj (A.2.2.1 (code o) (code o.swap) (code o') (code o'.swap) (complement o) (complement o') (congrArg code h))
private theorem swapInjCF {x y : Ordering} (h : x.swap=y.swap) : x=y :=
  codeInj (A.1 (code x) (code x.swap) (code y) (complement x) ((congrArg (fun t => code y+code t) h).trans (complement y)))

theorem cmpSwapCF {α : Type u} [Preorder α] [DecidableLT α] (a b : α) : (cmp a b).swap = cmp b a := by
  have h := A.2.2.2.2.1 (code (cmp a b)) (code (cmp a b).swap) (bit (a<b)) (bit (b<a)) (complement (cmp a b)) (ltGraph a b)
  exact codeInj (A.2.2.2.1 _ _ _ _ h (ltGraph b a))

theorem cmpLESwapCF {α : Type u} [LE α] [@Std.Total α (·≤·)] [DecidableLE α] (a b : α) : (cmpLE a b).swap = cmpLE b a := by
  have h := A.2.2.2.2.1 (code (cmpLE a b)) (code (cmpLE a b).swap) (bit (a≤b)) (bit (b≤a)) (complement (cmpLE a b)) (leGraph a b)
  exact codeInj (A.2.2.2.1 _ _ _ _ h (leGraph b a))
private theorem bitRecode {α : Type u} [Preorder α] [@Std.Total α (·≤·)] [DecidableLE α] [DecidableLT α] (x y : α) :
    bit (x≤y)+bit (y<x)=bit (y≤x)+bit (x<y) := by
  by_cases h : x≤y
  · by_cases k : y≤x
    · have hl : ¬x<y := fun v => (lt_iff_le_not_ge.mp v).2 k
      have kl : ¬y<x := fun v => (lt_iff_le_not_ge.mp v).2 h
      rw [bit,bit,bit,bit,if_pos h,if_pos k,if_neg hl,if_neg kl]
    · have hl : x<y := lt_iff_le_not_ge.mpr ⟨h,k⟩
      have kl : ¬y<x := lt_asymm hl
      rw [bit,bit,bit,bit,if_pos h,if_neg k,if_pos hl,if_neg kl]
  · have k : y≤x := (total_of (·≤·) x y).elim (fun hx => False.elim (h hx)) id
    have kl : y<x := lt_iff_le_not_ge.mpr ⟨k,h⟩
    have hl : ¬x<y := lt_asymm kl
    rw [bit,bit,bit,bit,if_neg h,if_pos k,if_neg hl,if_pos kl]

theorem cmpLEEqCF {α : Type u} [Preorder α] [@Std.Total α (·≤·)] [DecidableLE α] [DecidableLT α] (x y : α) : cmpLE x y = cmp x y :=
  codeInj (A.2.2.2.2.2.1 _ _ _ _ _ _ (leGraph x y) (ltGraph x y) (bitRecode x y))

private theorem tagLT {α : Type u} [Preorder α] [DecidableLT α] {x y : α} (h : x<y) : cmp x y = .lt := by
  have e := ltGraph x y
  rw [bit,bit,if_pos h,if_neg (lt_asymm h)] at e
  exact codeInj (A.2.2.2.2.2.2.1 _ e)
private theorem tagGT {α : Type u} [Preorder α] [DecidableLT α] {x y : α} (h : y<x) : cmp x y = .gt := by
  have e := ltGraph x y
  rw [bit,bit,if_neg (lt_asymm h),if_pos h] at e
  exact codeInj (A.2.2.2.2.2.2.2.2.1 _ e)
private theorem tagEQ {α : Type u} [Preorder α] [DecidableLT α] {x y : α} (h : x=y) : cmp x y = .eq := by
  cases h
  have e := ltGraph x x
  exact codeInj (A.2.2.2.2.2.2.2.1 _ _ e)

theorem cmpComparesCF {α : Type u} [LinearOrder α] (a b : α) : (cmp a b).Compares a b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [tagLT h]; exact h
  · rw [tagEQ h]; exact h
  · rw [tagGT h]; exact h

theorem cmpEqCF {α : Type u} [LinearOrder α] {a b : α} {o : Ordering} (h : o.Compares a b) : cmp a b = o := by
  cases o with
  | lt => exact tagLT h
  | eq => exact tagEQ h
  | gt => exact tagGT h

theorem cmpSymmCF {α : Type u} [LinearOrder α] {x y : α} {β : Type v} [LinearOrder β] {x' y' : β} : cmp x y = cmp x' y' ↔ cmp y x = cmp y' x' := by
  constructor
  · intro h; exact (cmpSwapCF x y).symm.trans ((congrArg Ordering.swap h).trans (cmpSwapCF x' y'))
  · intro h; exact swapInjCF ((cmpSwapCF x y).trans (h.trans (cmpSwapCF x' y').symm))

theorem cmpLtIffCF {α : Type u} [LinearOrder α] (x y : α) : cmp x y = .lt ↔ x<y :=
  ⟨fun h => by have z := cmpComparesCF x y; rw [h] at z; exact z,tagLT⟩
theorem cmpEqIffCF {α : Type u} [LinearOrder α] (x y : α) : cmp x y = .eq ↔ x=y :=
  ⟨fun h => by have z := cmpComparesCF x y; rw [h] at z; exact z,tagEQ⟩
theorem cmpGtIffCF {α : Type u} [LinearOrder α] (x y : α) : cmp x y = .gt ↔ y<x :=
  ⟨fun h => by have z := cmpComparesCF x y; rw [h] at z; exact z,tagGT⟩
end Peanlib.CompareTagExact
#print axioms Peanlib.CompareTagExact.swapEqCF
#print axioms Peanlib.CompareTagExact.cmpSwapCF
#print axioms Peanlib.CompareTagExact.cmpLESwapCF
#print axioms Peanlib.CompareTagExact.cmpLEEqCF
#print axioms Peanlib.CompareTagExact.cmpComparesCF
#print axioms Peanlib.CompareTagExact.cmpEqCF
#print axioms Peanlib.CompareTagExact.cmpSymmCF
#print axioms Peanlib.CompareTagExact.cmpLtIffCF
#print axioms Peanlib.CompareTagExact.cmpEqIffCF
#print axioms Peanlib.CompareTagExact.cmpGtIffCF
