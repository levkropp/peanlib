import ListOffDiagIndex
import Mathlib.Data.List.Enum
namespace Peanlib.ListZipQuantifiers
open Peanlib.FinTupleIndex
open Peanlib.ListOffDiagIndex
theorem allZip (c:Cert) {α:Type u} (l:List α) (k:Nat) (P:α×Nat→Prop) :
    (∀ x∈l.zipIdx k,P x) ↔ ∀ (i:Nat) (h:i<l.length),P (l.get ⟨i,h⟩,k+i) := by
  constructor
  · intro h i hi
    exact h _ (zipBack c l k ⟨i,hi⟩)
  · intro h p hp
    obtain ⟨a,n⟩:=p
    obtain ⟨i,hi,he⟩:=zipOrigin c l k a n hp
    have e:(l.get i,k+i.val)=(a,n) := Prod.ext he hi
    exact e ▸ h i.val i.isLt
theorem allZipZero (c:Cert) {α:Type u} (l:List α) (P:α×Nat→Prop) :
    (∀ x∈l.zipIdx,P x) ↔ ∀ (i:Nat) (h:i<l.length),P (l.get ⟨i,h⟩,i) := by
  constructor
  · intro h i hi
    exact (congrArg (Prod.mk (l.get ⟨i,hi⟩)) (Nat.zero_add i)) ▸ (allZip c l 0 P).mp h i hi
  · intro h
    apply (allZip c l 0 P).mpr
    intro i hi
    exact (congrArg (Prod.mk (l.get ⟨i,hi⟩)) (Nat.zero_add i)).symm ▸ h i hi
theorem existsZip (c:Cert) {α:Type u} (l:List α) (k:Nat) (P:α×Nat→Prop) :
    (∃ x∈l.zipIdx k,P x) ↔ ∃ (i:Nat) (h:i<l.length),P (l.get ⟨i,h⟩,k+i) := by
  constructor
  · intro h
    obtain ⟨⟨a,n⟩,hp,h⟩:=h
    obtain ⟨i,hi,he⟩:=zipOrigin c l k a n hp
    have e:(l.get i,k+i.val)=(a,n) := Prod.ext he hi
    exact ⟨i.val,i.isLt,e.symm ▸ h⟩
  · intro h
    obtain ⟨i,hi,hp⟩:=h
    exact ⟨_,zipBack c l k ⟨i,hi⟩,hp⟩
theorem existsZipZero (c:Cert) {α:Type u} (l:List α) (P:α×Nat→Prop) :
    (∃ x∈l.zipIdx,P x) ↔ ∃ (i:Nat) (h:i<l.length),P (l.get ⟨i,h⟩,i) := by
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩:=(existsZip c l 0 P).mp h
    exact ⟨i,hi,(congrArg (Prod.mk (l.get ⟨i,hi⟩)) (Nat.zero_add i)) ▸ hp⟩
  · intro h
    obtain ⟨i,hi,hp⟩:=h
    exact (existsZip c l 0 P).mpr ⟨i,hi,(congrArg (Prod.mk (l.get ⟨i,hi⟩)) (Nat.zero_add i)).symm ▸ hp⟩
end Peanlib.ListZipQuantifiers
#print axioms Peanlib.ListZipQuantifiers.allZip
#print axioms Peanlib.ListZipQuantifiers.allZipZero
#print axioms Peanlib.ListZipQuantifiers.existsZip
#print axioms Peanlib.ListZipQuantifiers.existsZipZero

