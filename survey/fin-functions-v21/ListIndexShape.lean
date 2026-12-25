import ListFirstShape
import Mathlib.Data.List.Basic
namespace Peanlib.ListIndexShape
open Peanlib.ListBoolCount hiding Cert
open Peanlib.ListFirstShape
theorem goMin {α:Type u} (p:α→Bool) (l:List α) (i k:Nat) (hk:k<l.length) (hm:readBool p l k=1)
    (before:∀ j<k,readBool p l j≠1) : List.findIdx.go p l i=i+k := by
  induction l generalizing i k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih =>
    cases k with
    | zero =>
      change (bif p a then i else List.findIdx.go p l (i+1))=i
      rw [bitOne p a hm]
      rfl
    | succ k =>
      have hp := bitNotOne p a (before 0 (Nat.succ_pos k))
      change (bif p a then i else List.findIdx.go p l (i+1))=i+(k+1)
      rw [hp,ih (i+1) k (Nat.lt_of_succ_lt_succ hk) hm (fun j hj=>before (j+1) (Nat.succ_lt_succ hj))]
      exact Nat.succ_add i k
theorem goAbsent {α:Type u} (p:α→Bool) (l:List α) (i:Nat) (h:∀ a∈l,p a=false) :
    List.findIdx.go p l i=i+l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    change (bif p a then i else List.findIdx.go p l (i+1))=i+(l.length+1)
    rw [h a (.head _),ih (i+1) (fun b hb=>h b (.tail _ hb))]
    exact Nat.succ_add _ _
theorem goOffset {α:Type u} (p:α→Bool) (l:List α) (i:Nat) : List.findIdx.go p l i=i+l.findIdx p := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    change (bif p a then i else List.findIdx.go p l (i+1))=i+(bif p a then 0 else List.findIdx.go p l 1)
    cases hp:p a with
    | true => rfl
    | false =>
      change List.findIdx.go p l (i+1)=i+List.findIdx.go p l 1
      rw [ih (i+1),ih 1]
      exact Nat.add_assoc _ _ _
theorem readAppend {α:Type u} (p:α→Bool) (l r:List α) (k:Nat) (hk:k<l.length) :
    readBool p (l++r) k=readBool p l k := by
  induction l generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)
theorem appendLength {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem appendAbsent {α:Type u} (p:α→Bool) (l r:List α) (i:Nat) (h:∀ a∈l,p a=false) :
    List.findIdx.go p (l++r) i=List.findIdx.go p r (i+l.length) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    change (bif p a then i else List.findIdx.go p (l++r) (i+1))=List.findIdx.go p r (i+(l.length+1))
    rw [h a (.head _),ih (i+1) (fun b hb=>h b (.tail _ hb)),Nat.succ_add]
    rfl
theorem memberCases {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) : a∈l ∨ a∉l := by
  induction l with
  | nil => exact Or.inr (fun h=>nomatch h)
  | cons b l ih =>
    cases e:b==a with
    | true =>
      have eq := LawfulBEq.eq_of_beq e
      subst b
      exact Or.inl (.head _)
    | false =>
      cases ih with
      | inl h => exact Or.inl (.tail _ h)
      | inr h =>
        apply Or.inr
        intro hh
        cases hh with
        | head => exact Bool.noConfusion (e.symm.trans (BEq.rfl (a:=a)))
        | tail _ hh => exact h hh
theorem absentBits {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∉l) : ∀ b∈l,(b==a)=false := by
  intro b hb
  cases e:b==a with
  | false => rfl
  | true => exact False.elim (h ((LawfulBEq.eq_of_beq e) ▸ hb))
theorem memIdxLt (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (ha:a∈l) : l.idxOf a<l.length := by
  apply Decidable.byContradiction
  intro no
  let p := fun b:α=>b==a
  apply firstMarked cert p l ⟨a,ha,BEq.rfl⟩
  intro k hk hm before
  apply no
  have e := goMin p l 0 k hk hm before
  change l.idxOf a=0+k at e
  rw [Nat.zero_add] at e
  exact e.symm ▸ hk
theorem idxAbsent (_cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∉l) : l.idxOf a=l.length := by
  have e := goAbsent (fun b=>b==a) l 0 (absentBits l a h)
  change l.idxOf a=0+l.length at e
  exact e.trans (Nat.zero_add _)
theorem idxEqLength (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) : l.idxOf a=l.length↔a∉l :=
  ⟨fun h hm=>Nat.ne_of_lt (memIdxLt cert l a hm) h,idxAbsent cert l a⟩
theorem idxAppendMem (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (a:α) (ha:a∈l) :
    (l++r).idxOf a=l.idxOf a := by
  apply Decidable.byContradiction
  intro no
  let p := fun b:α=>b==a
  apply firstMarked cert p l ⟨a,ha,BEq.rfl⟩
  intro k hk hm before
  have hb : k<(l++r).length := (appendLength l r).symm ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  have el := goMin p l 0 k hk hm before
  have ew := goMin p (l++r) 0 k hb ((readAppend p l r k hk).trans hm)
    (fun j hj=>fun e=>before j hj ((readAppend p l r j (Nat.lt_trans hj hk)).symm.trans e))
  exact no (ew.trans el.symm)
theorem idxAppendAbsent (_cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (a:α) (h:a∉l) :
    (l++r).idxOf a=l.length+r.idxOf a := by
  let p := fun b:α=>b==a
  have e := appendAbsent p l r 0 (absentBits l a h)
  rw [Nat.zero_add] at e
  exact e.trans (goOffset p r l.length)
theorem prefixLe (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l<+:r) (a:α) : l.idxOf a≤r.idxOf a := by
  obtain ⟨z,rfl⟩ := h
  cases memberCases l a with
  | inl h => exact Nat.le_of_eq (idxAppendMem cert l z a h).symm
  | inr h => rw [idxAbsent cert l a h,idxAppendAbsent cert l z a h]; exact Nat.le_add_right _ _
theorem prefixEq (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l<+:r) (a:α) (ha:a∈l) : l.idxOf a=r.idxOf a := by
  obtain ⟨z,rfl⟩ := h
  exact (idxAppendMem cert l z a ha).symm
theorem prefixMemIff (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l<+:r) (a:α) : a∈l↔r.idxOf a<l.length := by
  obtain ⟨z,rfl⟩ := h
  constructor
  · intro hm
    rw [idxAppendMem cert l z a hm]
    exact memIdxLt cert l a hm
  · intro h
    cases memberCases l a with
    | inl hm => exact hm
    | inr hm =>
      rw [idxAppendAbsent cert l z a hm] at h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) h)
theorem suffixBound (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l<:+r) (a:α) : r.idxOf a≤r.length-l.length+l.idxOf a := by
  obtain ⟨z,rfl⟩ := h
  have e : (z++l).length-l.length=z.length := by
    rw [appendLength,Nat.add_comm]
    exact Peanlib.FinTableBase.undo _ _
  rw [e]
  cases memberCases z a with
  | inr hm => exact Nat.le_of_eq (idxAppendAbsent cert z l a hm)
  | inl hm =>
    rw [idxAppendMem cert z l a hm]
    exact Nat.le_trans (Nat.le_of_lt (memIdxLt cert z a hm)) (Nat.le_add_right _ _)
theorem suffixAdd (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l<:+r) (a:α) :
    r.idxOf a+l.length≤l.idxOf a+r.length := by
  obtain ⟨z,rfl⟩ := h
  have hb := suffixBound cert l (z++l) ⟨z,rfl⟩ a
  have e : (z++l).length-l.length=z.length := by rw [appendLength,Nat.add_comm]; exact Peanlib.FinTableBase.undo _ _
  rw [e] at hb
  have h' := Nat.add_le_add_right hb l.length
  rw [appendLength]
  exact Eq.mp (congrArg (fun n=>(z++l).idxOf a+l.length≤n)
    ((congrArg (fun n=>n+l.length) (Nat.add_comm z.length (l.idxOf a))).trans (Nat.add_assoc _ _ _))) h'
end Peanlib.ListIndexShape
#print axioms Peanlib.ListIndexShape.goMin
#print axioms Peanlib.ListIndexShape.goAbsent
#print axioms Peanlib.ListIndexShape.goOffset
#print axioms Peanlib.ListIndexShape.readAppend
#print axioms Peanlib.ListIndexShape.appendLength
#print axioms Peanlib.ListIndexShape.appendAbsent
#print axioms Peanlib.ListIndexShape.memberCases
#print axioms Peanlib.ListIndexShape.absentBits
#print axioms Peanlib.ListIndexShape.memIdxLt
#print axioms Peanlib.ListIndexShape.idxAbsent
#print axioms Peanlib.ListIndexShape.idxEqLength
#print axioms Peanlib.ListIndexShape.idxAppendMem
#print axioms Peanlib.ListIndexShape.idxAppendAbsent
#print axioms Peanlib.ListIndexShape.prefixLe
#print axioms Peanlib.ListIndexShape.prefixEq
#print axioms Peanlib.ListIndexShape.prefixMemIff
#print axioms Peanlib.ListIndexShape.suffixBound
#print axioms Peanlib.ListIndexShape.suffixAdd
