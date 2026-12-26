import FactorView
import Mathlib.Data.Nat.Factorization.Basic
namespace Peanlib.MultiplesView
open Peanlib.ScopeListSum Peanlib.Compare
theorem divisorRangeUpperEq (a k : Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))

theorem divisorRangeMem (a k x : Nat) : x∈List.range' a k ↔ a≤x ∧ x<a+k := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 (Eq.mp (congrArg (Nat.lt x) (Nat.add_zero a)) h.2))
  | succ k ih =>
    change x∈a::List.range' (a+1) k ↔ a≤x ∧ x<a+(k+1)
    constructor
    · intro hm
      cases hm with
      | head => exact ⟨Nat.le_refl _,Nat.add_lt_add_left (Nat.zero_lt_succ k) x⟩
      | tail _ hm =>
        have h := (ih (a+1)).mp hm
        exact ⟨Nat.le_trans (Nat.le_succ a) h.1,Eq.mp (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩
    · intro h
      by_cases e:x=a
      · exact Eq.mpr (congrArg (fun t=>t∈a::List.range' (a+1) k) e) (List.Mem.head _)
      · exact List.Mem.tail a ((ih (a+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun h=>e h.symm),
          Eq.mpr (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩)

theorem divisorRangeSnoc (a k : Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (divisorRangeUpperEq a k)))

theorem pairAppendAssoc (l m n : List Nat) : (l++m)++n=l++(m++n) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeLoopAppend (k : Nat) (l : List Nat) :
    List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e := divisorRangeSnoc 0 k
    have eq := e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    exact (ih (k::l)).trans ((pairAppendAssoc (List.range' 0 k) [k] l).symm.trans (congrArg (·++l) eq.symm))

theorem cleanAppendNilNat (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeRange' (k : Nat) : List.range k=List.range' 0 k :=
  (cleanRangeLoopAppend k []).trans (cleanAppendNilNat _)

theorem cleanRangeMem (k d : Nat) : d∈List.range k ↔ d<k := by
  rw [cleanRangeRange']
  constructor
  · intro h
    exact Eq.mp (congrArg (Nat.lt d) (Nat.zero_add k)) ((divisorRangeMem 0 k d).mp h).2
  · intro h
    exact (divisorRangeMem 0 k d).mpr ⟨Nat.zero_le _,Eq.mpr (congrArg (Nat.lt d) (Nat.zero_add k)) h⟩

theorem filterMember (f:Nat→Bool) (l:List Nat) (d:Nat) : d∈l.filter f ↔ d∈l ∧ f d=true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    by_cases h : f a=true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro H
        cases H with
        | head => exact ⟨List.Mem.head _,h⟩
        | tail _ H => exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hD := H.2
        cases H.1 with
        | head => exact List.Mem.head _
        | tail _ H => exact List.Mem.tail _ (ih.mpr ⟨H,hD⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro H; exact ⟨List.Mem.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro H
        have hd := H.2
        cases H.1 with
        | head => exact False.elim (h hd)
        | tail _ H => exact ih.mpr ⟨H,hd⟩

def mTest (p d:Nat):Bool := @decide _ (cleanDvdDec p d)
def positiveTest (p d:Nat):Bool := @decide (d≠0 ∧ p∣d) (@instDecidableAnd _ _ inferInstance (cleanDvdDec p d))
def shiftTest (p d:Nat):Bool := mTest p (d+1)
def positiveCount (N p:Nat) := ((List.range (N+1)).filter (positiveTest p)).length
def shiftedCount (N p:Nat) := ((List.range N).filter (shiftTest p)).length
def intervalCount (N p:Nat) := ((List.range' 1 N).filter (mTest p)).length
end Peanlib.MultiplesView
