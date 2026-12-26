import ListIndexShape
namespace Peanlib.ListIndexRange
open Peanlib.ListIndexShape
open Peanlib.ListFirstShape (Cert)
theorem takeAppend {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => exact congrArg (List.cons a) (ih n)
theorem takePrefix {α:Type u} (l:List α) (n:Nat) : l.take n<+:l := ⟨l.drop n,takeAppend l n⟩
theorem ltTake {α:Type u} (l:List α) (n i:Nat) : i<(l.take n).length↔i<n ∧ i<l.length := by
  induction l generalizing n i with
  | nil =>
    cases n with
    | zero => exact ⟨fun h=>False.elim (Nat.not_lt_zero _ h),fun h=>False.elim (Nat.not_lt_zero _ h.2)⟩
    | succ n => exact ⟨fun h=>False.elim (Nat.not_lt_zero _ h),fun h=>False.elim (Nat.not_lt_zero _ h.2)⟩
  | cons a l ih =>
    cases n with
    | zero => exact ⟨fun h=>False.elim (Nat.not_lt_zero _ h),fun h=>False.elim (Nat.not_lt_zero _ h.1)⟩
    | succ n =>
      cases i with
      | zero => exact ⟨fun _=>⟨Nat.succ_pos _,Nat.succ_pos _⟩,fun _=>Nat.succ_pos _⟩
      | succ i =>
        constructor
        · intro h
          obtain ⟨h1,h2⟩ := (ih n i).mp (Nat.lt_of_succ_lt_succ h)
          exact ⟨Nat.succ_lt_succ h1,Nat.succ_lt_succ h2⟩
        · intro h
          exact Nat.succ_lt_succ ((ih n i).mpr ⟨Nat.lt_of_succ_lt_succ h.1,Nat.lt_of_succ_lt_succ h.2⟩)
theorem memTakeIff (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (n:Nat) (ha:a∈l) :
    a∈l.take n↔l.idxOf a<n := by
  constructor
  · intro h
    exact ((ltTake l n (l.idxOf a)).mp ((prefixMemIff cert (l.take n) l (takePrefix l n) a).mp h)).1
  · intro h
    exact (prefixMemIff cert (l.take n) l (takePrefix l n) a).mpr ((ltTake l n (l.idxOf a)).mpr ⟨h,memIdxLt cert l a ha⟩)
theorem dropAsTake {α:Type u} (l:List α) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change a::(b::l).dropLast=a::(b::l).take l.length
      exact congrArg (List.cons a) ih
theorem dropPrefix {α:Type u} (l:List α) : l.dropLast<+:l := Eq.mpr (congrArg (fun z=>z<+:l) (dropAsTake l)) (takePrefix l (l.length-1))
theorem memDropIff (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (ha:a∈l) :
    a∈l.dropLast↔l.idxOf a<l.length-1 := by
  rw [dropAsTake]
  exact memTakeIff cert l a (l.length-1) ha
theorem prefixMember {α:Type u} (l r:List α) (h:l<+:r) (a:α) (ha:a∈l) : a∈r := by
  obtain ⟨z,rfl⟩ := h
  induction ha with
  | head l => exact .head _
  | tail b h ih => exact .tail _ ih
theorem dropSucc (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (ha:a∈l.dropLast) :
    l.idxOf a+1<l.length := by
  have hm := prefixMember l.dropLast l (dropPrefix l) a ha
  have h := (memDropIff cert l a hm).mp ha
  cases l with
  | nil => cases hm
  | cons b l => exact Nat.succ_lt_succ h
theorem getLastMember {α:Type u} (l:List α) (h:l≠[]) : l.getLast h∈l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    cases l with
    | nil => exact .head _
    | cons b l =>
      change (b::l).getLast (fun e=>nomatch e)∈a::b::l
      exact .tail _ (ih (fun e=>nomatch e))
theorem idxGetLast (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (h:l≠[]) (hnot:l.getLast h∉l.dropLast) :
    l.idxOf (l.getLast h)=l.length-1 := by
  have hm := getLastMember l h
  have hi := memIdxLt cert l (l.getLast h) hm
  have lo : l.length-1≤l.idxOf (l.getLast h) :=
    Nat.le_of_not_gt (fun hb=>hnot ((memDropIff cert l (l.getLast h) hm).mpr hb))
  apply Nat.le_antisymm _ lo
  cases l with
  | nil => exact False.elim (h rfl)
  | cons a l => exact Nat.le_of_lt_succ hi
end Peanlib.ListIndexRange
#print axioms Peanlib.ListIndexRange.takeAppend
#print axioms Peanlib.ListIndexRange.takePrefix
#print axioms Peanlib.ListIndexRange.ltTake
#print axioms Peanlib.ListIndexRange.memTakeIff
#print axioms Peanlib.ListIndexRange.dropAsTake
#print axioms Peanlib.ListIndexRange.dropPrefix
#print axioms Peanlib.ListIndexRange.memDropIff
#print axioms Peanlib.ListIndexRange.prefixMember
#print axioms Peanlib.ListIndexRange.dropSucc
#print axioms Peanlib.ListIndexRange.getLastMember
#print axioms Peanlib.ListIndexRange.idxGetLast

