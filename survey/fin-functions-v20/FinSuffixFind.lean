import FinPredicateSupport
namespace Peanlib.FinSuffixFind
open Peanlib.FinPredicate
def zero (n : Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
theorem tailExists {n:Nat} (p:Fin (n+1)→Prop) (h:∃i,p i) (h0:¬p (zero n)) : ∃i:Fin n,p i.succ := by
  obtain ⟨⟨j,hj⟩,hp⟩ := h
  cases j with
  | zero => exact False.elim (h0 hp)
  | succ j => exact ⟨⟨j,Nat.le_of_succ_le_succ hj⟩,hp⟩
theorem notZero (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] (h:∃i,p i) (h0:¬p (zero n)) :
    FinFindClean.find p h=(FinFindClean.find (fun i=>p i.succ) (tailExists p h h0)).succ := by
  apply (eqIff cert p h _).mpr
  refine ⟨spec cert (fun i=>p i.succ) _,?_⟩
  intro ⟨j,hj⟩ hlt
  cases j with
  | zero => exact h0
  | succ j => exact min cert (fun i=>p i.succ) _ ⟨j,Nat.le_of_succ_le_succ hj⟩ (Nat.le_of_succ_le_succ hlt)
theorem eqDite (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] (h:∃i,p i) :
    FinFindClean.find p h=if h0:p (zero n) then zero n else
      (FinFindClean.find (fun i=>p i.succ) (tailExists p h h0)).succ := by
  by_cases hp : p (zero n)
  · rw [dif_pos hp]
    exact (eqZero cert p h).mpr hp
  · rw [dif_neg hp]
    exact notZero cert p h hp
theorem offsetExists {m n:Nat} (p:Fin (m+n)→Prop) [DecidablePred p] (h:∃i,p i) (hs:p (FinFindClean.find p h)) (hm:m≤(FinFindClean.find p h).val) :
    ∃i:Fin n,p (i.natAdd m) := by
  obtain ⟨k,e⟩ := Nat.le.dest hm
  have hk : k<n := Nat.lt_of_add_lt_add_left (Eq.mpr (congrArg (fun z=>z<m+n) e) (FinFindClean.find p h).isLt)
  exact ⟨⟨k,hk⟩,Eq.mp (congrArg p (Fin.ext e.symm)) hs⟩
theorem offset (cert : Cert) {m n:Nat} (p:Fin (m+n)→Prop) [DecidablePred p] (h:∃i,p i)
    (hm:m≤(FinFindClean.find p h).val) :
    FinFindClean.find p h=(FinFindClean.find (fun i=>p (i.natAdd m)) (offsetExists p h (FinFindClean.findSpec p h) hm)).natAdd m := by
  apply (eqIff cert p h _).mpr
  refine ⟨spec cert (fun i=>p (i.natAdd m)) _,?_⟩
  intro i hi hp
  by_cases hb : i.val<m
  · exact min cert p h i (Nat.lt_of_lt_of_le hb hm) hp
  · obtain ⟨k,e⟩ := Nat.le.dest (Nat.le_of_not_gt hb)
    have hk : k<n := Nat.lt_of_add_lt_add_left (Eq.mpr (congrArg (fun z=>z<m+n) e) i.isLt)
    have he : i=(⟨k,hk⟩ : Fin n).natAdd m := Fin.ext e.symm
    have hlt : k<(FinFindClean.find (fun i=>p (i.natAdd m)) (offsetExists p h (FinFindClean.findSpec p h) hm)).val :=
      Nat.lt_of_add_lt_add_left (Eq.mpr (congrArg (fun z=>z<((FinFindClean.find (fun i=>p (i.natAdd m)) (offsetExists p h (FinFindClean.findSpec p h) hm)).natAdd m).val) e) hi)
    exact min cert (fun i=>p (i.natAdd m)) _ ⟨k,hk⟩ hlt (Eq.mp (congrArg p he) hp)
end Peanlib.FinSuffixFind
#print axioms Peanlib.FinSuffixFind.zero
#print axioms Peanlib.FinSuffixFind.tailExists
#print axioms Peanlib.FinSuffixFind.notZero
#print axioms Peanlib.FinSuffixFind.eqDite
#print axioms Peanlib.FinSuffixFind.offsetExists
#print axioms Peanlib.FinSuffixFind.offset
