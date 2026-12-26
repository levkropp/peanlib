import FinTupleCons
import FinTupleInsert
namespace Peanlib.FinTuplePartitions
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTupleCons
theorem addPartition (c:Cert) {m n:Nat} (i:Fin (m+n)) : (∃ j:Fin m, Fin.castAdd n j=i) ∨ ∃ j:Fin n, Fin.natAdd m j=i := by
  by_cases h:i.val<m
  · exact Or.inl ⟨i.castLT h,leftEq i h⟩
  · have ge := (nLeIff _ _).mp (notLt c i.val m (fun h'=>h ((nLtIff _ _).mp h')))
    let j:Fin n := ⟨i.val-m,(nLtIff _ _).mp (subBound c m n i.val (i.val-m) (addSub ge) ((nLtIff _ _).mpr i.isLt))⟩
    exact Or.inr ⟨j,Fin.eq_of_val_eq (addSub ge)⟩
theorem lastPartition (c:Cert) {n:Nat} (i:Fin (n+1)) : i=Fin.last n ∨ ∃ j:Fin n, j.castSucc=i := by
  by_cases h:i.val<n
  · exact Or.inr ⟨⟨i.val,h⟩,Fin.eq_of_val_eq rfl⟩
  · have ge := notLt c i.val n (fun h'=>h ((nLtIff _ _).mp h'))
    exact Or.inl (Fin.eq_of_val_eq (lastIndex c n i.val ge ((nLtIff _ _).mpr i.isLt)))
theorem holePartition (c:Cert) {n:Nat} (p i:Fin (n+1)) : i=p ∨ ∃ j:Fin n, i=p.succAbove j := by
  by_cases e:i=p
  · exact Or.inl e
  · by_cases h:i<p
    · exact Or.inr ⟨belowIndex p i h,(belowEq p i h).symm⟩
    · have ge := (nLeIff _ _).mp (notLt c i.val p.val (fun h'=>h ((nLtIff _ _).mp h')))
      have hp : p<i := Nat.lt_of_le_of_ne ge (fun h'=>e (Fin.eq_of_val_eq h'.symm))
      exact Or.inr ⟨aboveIndex p i hp,(aboveEq p i hp).symm⟩
theorem forallAdd (c:Cert) {m n:Nat} (P:Fin (m+n)→Prop) :
    (∀ i,P i) ↔ (∀ i:Fin m,P (Fin.castAdd n i)) ∧ (∀ i:Fin n,P (Fin.natAdd m i)) := by
  constructor
  · intro h; exact ⟨fun i=>h _,fun i=>h _⟩
  · intro h i
    cases addPartition c i with
    | inl h' => obtain ⟨j,e⟩:=h'; exact e ▸ h.1 j
    | inr h' => obtain ⟨j,e⟩:=h'; exact e ▸ h.2 j
theorem forallLast (c:Cert) {n:Nat} (P:Fin (n+1)→Prop) :
    (∀ i,P i) ↔ P (Fin.last n) ∧ ∀ i:Fin n,P i.castSucc := by
  constructor
  · intro h; exact ⟨h _,fun i=>h _⟩
  · intro h i
    cases lastPartition c i with
    | inl e => exact e.symm ▸ h.1
    | inr h' => obtain ⟨j,e⟩:=h'; exact e ▸ h.2 j
theorem existsLast (c:Cert) {n:Nat} (P:Fin (n+1)→Prop) :
    (∃ i,P i) ↔ P (Fin.last n) ∨ ∃ i:Fin n,P i.castSucc := by
  constructor
  · intro h; obtain ⟨i,hi⟩:=h
    cases lastPartition c i with
    | inl e => exact Or.inl (e ▸ hi)
    | inr h' => obtain ⟨j,e⟩:=h'; exact Or.inr ⟨j,e.symm ▸ hi⟩
  · intro h; cases h with
    | inl h' => exact ⟨_,h'⟩
    | inr h' => obtain ⟨j,hj⟩:=h'; exact ⟨_,hj⟩
theorem forallHole (c:Cert) {n:Nat} (P:Fin (n+1)→Prop) (p:Fin (n+1)) :
    (∀ i,P i) ↔ P p ∧ ∀ i,P (p.succAbove i) := by
  constructor
  · intro h; exact ⟨h _,fun i=>h _⟩
  · intro h i
    cases holePartition c p i with
    | inl e => exact e.symm ▸ h.1
    | inr h' => obtain ⟨j,e⟩:=h'; exact e.symm ▸ h.2 j
theorem existsHole (c:Cert) {n:Nat} (P:Fin (n+1)→Prop) (p:Fin (n+1)) :
    (∃ i,P i) ↔ P p ∨ ∃ i,P (p.succAbove i) := by
  constructor
  · intro h; obtain ⟨i,hi⟩:=h
    cases holePartition c p i with
    | inl e => exact Or.inl (e ▸ hi)
    | inr h' => obtain ⟨j,e⟩:=h'; exact Or.inr ⟨j,e ▸ hi⟩
  · intro h; cases h with
    | inl h' => exact ⟨_,h'⟩
    | inr h' => obtain ⟨j,hj⟩:=h'; exact ⟨_,hj⟩
theorem consLeft (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (x:∀ i:Fin n,α i.succ) :
    Function.Injective (fun a=>consCF a x) := by
  intro a b h
  have e := congrArg (fun f=>f (zeroAt n)) h
  exact (consZero c a x).symm.trans (e.trans (consZero c b x))
theorem snocRight (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (x:∀ i:Fin n,α i.castSucc) :
    Function.Injective (Fin.snoc x) := by
  intro a b h
  have e := congrArg (fun f=>f (Fin.last n)) h
  exact (snocLast c x a).symm.trans (e.trans (snocLast c x b))
end Peanlib.FinTuplePartitions
#print axioms Peanlib.FinTuplePartitions.addPartition
#print axioms Peanlib.FinTuplePartitions.lastPartition
#print axioms Peanlib.FinTuplePartitions.holePartition
#print axioms Peanlib.FinTuplePartitions.forallAdd
#print axioms Peanlib.FinTuplePartitions.forallLast
#print axioms Peanlib.FinTuplePartitions.existsLast
#print axioms Peanlib.FinTuplePartitions.forallHole
#print axioms Peanlib.FinTuplePartitions.existsHole
#print axioms Peanlib.FinTuplePartitions.consLeft
#print axioms Peanlib.FinTuplePartitions.snocRight
