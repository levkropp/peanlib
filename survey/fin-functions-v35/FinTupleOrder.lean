import FinTupleInjective
namespace Peanlib.FinTupleOrder
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTupleCons
open Peanlib.FinTuplePartitions
open Peanlib.FinTupleInjective
theorem leCons (c:Cert) {n:Nat} {α:Fin (n+1)→Type u} [∀ i,Preorder (α i)] (x:α (zeroAt n)) (q:∀ i,α i) (p:∀ i:Fin n,α i.succ) :
    (∀ i,q i≤consCF x p i) ↔ q (zeroAt n)≤x ∧ ∀ j:Fin n,q j.succ≤p j := by
  constructor
  · intro h
    exact ⟨(consZero c x p) ▸ h _,fun j=>(consSucc c x p j) ▸ h _⟩
  · intro h i
    cases zeroPartition c i with
    | inl e => exact e.symm ▸ (consZero c x p).symm ▸ h.1
    | inr h' => obtain ⟨j,e⟩:=h'; exact e.symm ▸ (consSucc c x p j).symm ▸ h.2 j
theorem consLe (c:Cert) {n:Nat} {α:Fin (n+1)→Type u} [∀ i,Preorder (α i)] (x:α (zeroAt n)) (q:∀ i,α i) (p:∀ i:Fin n,α i.succ) :
    (∀ i,consCF x p i≤q i) ↔ x≤q (zeroAt n) ∧ ∀ j:Fin n,p j≤q j.succ := by
  constructor
  · intro h
    exact ⟨(consZero c x p) ▸ h _,fun j=>(consSucc c x p j) ▸ h _⟩
  · intro h i
    cases zeroPartition c i with
    | inl e => exact e.symm ▸ (consZero c x p).symm ▸ h.1
    | inr h' => obtain ⟨j,e⟩:=h'; exact e.symm ▸ (consSucc c x p j).symm ▸ h.2 j
theorem consLeCons (c:Cert) {n:Nat} {α:Fin (n+1)→Type u} [∀ i,Preorder (α i)] (x0 y0:α (zeroAt n)) (x y:∀ i:Fin n,α i.succ) :
    (∀ i,consCF x0 x i≤consCF y0 y i) ↔ x0≤y0 ∧ ∀ j:Fin n,x j≤y j := by
  constructor
  · intro h
    obtain ⟨h0,hs⟩:=(consLe c x0 (consCF y0 y) x).mp h
    exact ⟨(consZero c y0 y) ▸ h0,fun j=>(consSucc c y0 y j) ▸ hs j⟩
  · intro h
    apply (consLe c x0 (consCF y0 y) x).mpr
    exact ⟨(consZero c y0 y).symm ▸ h.1,fun j=>(consSucc c y0 y j).symm ▸ h.2 j⟩
theorem insertSame {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:α i) (p:∀ j,α (i.succAbove j)) :
    insertCF i x p i=x := by unfold insertCF; rw [dif_pos rfl]
theorem insertLe (c:Cert) {n:Nat} {α:Fin (n+1)→Type u} [∀ i,Preorder (α i)] (i:Fin (n+1)) (x:α i)
    (p:∀ j,α (i.succAbove j)) (q:∀ j,α j) :
    (∀ j,insertCF i x p j≤q j) ↔ x≤q i ∧ ∀ j,p j≤q (i.succAbove j) := by
  constructor
  · intro h
    exact ⟨(insertSame i x p) ▸ h _,fun j=>(insertSuccAbove c i x p j) ▸ h _⟩
  · intro h j
    cases holePartition c i j with
    | inl e => exact e.symm ▸ (insertSame i x p).symm ▸ h.1
    | inr hh => obtain ⟨k,e⟩:=hh; exact e.symm ▸ (insertSuccAbove c i x p k).symm ▸ h.2 k
theorem leInsert (c:Cert) {n:Nat} {α:Fin (n+1)→Type u} [∀ i,Preorder (α i)] (i:Fin (n+1)) (x:α i)
    (p:∀ j,α (i.succAbove j)) (q:∀ j,α j) :
    (∀ j,q j≤insertCF i x p j) ↔ q i≤x ∧ ∀ j,q (i.succAbove j)≤p j := by
  constructor
  · intro h
    exact ⟨(insertSame i x p) ▸ h _,fun j=>(insertSuccAbove c i x p j) ▸ h _⟩
  · intro h j
    cases holePartition c i j with
    | inl e => exact e.symm ▸ (insertSame i x p).symm ▸ h.1
    | inr hh => obtain ⟨k,e⟩:=hh; exact e.symm ▸ (insertSuccAbove c i x p k).symm ▸ h.2 k
end Peanlib.FinTupleOrder
#print axioms Peanlib.FinTupleOrder.leCons
#print axioms Peanlib.FinTupleOrder.consLe
#print axioms Peanlib.FinTupleOrder.consLeCons
#print axioms Peanlib.FinTupleOrder.insertSame
#print axioms Peanlib.FinTupleOrder.insertLe
#print axioms Peanlib.FinTupleOrder.leInsert
