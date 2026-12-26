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
def readHit {α:Type u} (p:α→Bool) : List α→Nat→Nat
  | [],0 => 1
  | [],_+1 => 0
  | a::_,0 => bit p a
  | _::l,k+1 => readHit p l k
theorem hitBefore {α:Type u} (p:α→Bool) (l:List α) (k:Nat) (hk:k<l.length) : readHit p l k=readBool p l k := by
  induction l generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)
theorem findHead {α:Type u} (p:α→Bool) (a:α) (l:List α) :
    (a::l).findIdx p=(bif p a then 0 else l.findIdx p+1) := by
  change (bif p a then 0 else List.findIdx.go p l 1)=(bif p a then 0 else l.findIdx p+1)
  cases e:p a with
  | true => rfl
  | false => exact (goOffset p l 1).trans (Nat.add_comm _ _)
theorem findBound {α:Type u} (p:α→Bool) (l:List α) : l.findIdx p≤l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [findHead]
    cases p a with
    | true => exact Nat.zero_le _
    | false => exact Nat.succ_le_succ ih
theorem findHit {α:Type u} (p:α→Bool) (l:List α) : readHit p l (l.findIdx p)=1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [findHead]
    cases e:p a with
    | true => exact if_pos e
    | false => exact ih
theorem absentEnd (cert:Cert) {α:Type u} (p:α→Bool) (l:List α) (h:∀ a∈l,p a=false) : l.findIdx p=l.length := by
  open Peanlib.FinTableBase in
  apply Decidable.byContradiction
  intro no
  apply tableExists (Peanlib.FinPredicate.append cert) (readHit p l) (l.length+1)
  intro a ha
  apply ha
  intro b t
  have before : ∀ k,NLt k l.length→¬Cell a b k 1 := by
    intro k hk he
    have ht := (nLtIff _ _).mp hk
    have live := t k ((nLtIff _ _).mpr (Nat.lt_trans ht (Nat.lt_succ_self _)))
    obtain ⟨x,hx,ex⟩ := readOrigin p l k ht
    have hzero := (hitBefore p l k ht).trans (ex.trans (if_neg (fun hp=>Bool.noConfusion ((h x hx).symm.trans hp))))
    exact Nat.noConfusion ((cellUnique live he).symm.trans hzero)
  have marker : Cell a b (l.findIdx p) 1 := Eq.mp (congrArg (Cell a b (l.findIdx p)) (findHit p l))
    (t (l.findIdx p) ((nLtIff _ _).mpr (Nat.lt_succ_of_le (findBound p l))))
  have lo := (nLeIff _ _).mp (Peanlib.FinPredicate.compare cert a b l.length (l.findIdx p) before marker)
  exact no (Nat.le_antisymm (findBound p l) lo)
theorem goAppendEnd {α:Type u} (p:α→Bool) (l r:List α) (i:Nat) (h:l.findIdx p=l.length) :
    List.findIdx.go p (l++r) i=List.findIdx.go p r (i+l.length) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [findHead] at h
    cases e:p a with
    | true =>
      rw [e] at h
      exact False.elim (Nat.noConfusion (show 0=l.length+1 from h))
    | false =>
      rw [e] at h
      have ht : l.findIdx p=l.length := Nat.succ.inj (show l.findIdx p+1=l.length+1 from h)
      change (bif p a then i else List.findIdx.go p (l++r) (i+1))=List.findIdx.go p r (i+(l.length+1))
      rw [e,ih (i+1) ht,Nat.succ_add]
      rfl
theorem idxAbsent (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∉l) : l.idxOf a=l.length := by
  exact absentEnd cert (fun b=>b==a) l (absentBits l a h)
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
theorem idxAppendAbsent (cert:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (a:α) (h:a∉l) :
    (l++r).idxOf a=l.length+r.idxOf a := by
  let p := fun b:α=>b==a
  have e := goAppendEnd p l r 0 (idxAbsent cert l a h)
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

#print axioms Peanlib.ListIndexShape.hitBefore
#print axioms Peanlib.ListIndexShape.findHead
#print axioms Peanlib.ListIndexShape.findBound
#print axioms Peanlib.ListIndexShape.findHit
#print axioms Peanlib.ListIndexShape.absentEnd
#print axioms Peanlib.ListIndexShape.goAppendEnd

