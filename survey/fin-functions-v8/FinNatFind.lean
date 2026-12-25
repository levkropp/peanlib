import NatFindPA
namespace Peanlib.FinNatFind
open Peanlib.FinPredicate
def bounded {n:Nat} (p:Fin n→Prop) (k:Nat) := ∃ h:k<n,p ⟨k,h⟩
instance boundedDec {n:Nat} (p:Fin n→Prop) [DecidablePred p] : DecidablePred (bounded p) :=
  fun k=>exists_prop_decidable (fun h:k<n=>p ⟨k,h⟩)
theorem boundedExists {n:Nat} (p:Fin n→Prop) (h:∃i,p i) : ∃ k,bounded p k := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.val,i.isLt,hi⟩
theorem valFind (cert:Cert) {n:Nat} (p:Fin n→Prop) [DecidablePred p] (h:∃i,p i) :
    (FinFindClean.find p h).val=NatFindClean.find (bounded p) (boundedExists p h) := by
  symm
  apply (NatFindPA.eqIff cert (bounded p) (boundedExists p h) _).mpr
  refine ⟨⟨(FinFindClean.find p h).isLt,spec cert p h⟩,?_⟩
  intro k hk ⟨hkn,hp⟩
  exact min cert p h ⟨k,hkn⟩ hk hp
theorem natExists {n:Nat} (p:Nat→Prop) (h:∃k,k<n ∧ p k) : ∃ k,p k := by
  obtain ⟨k,hk,hp⟩ := h
  exact ⟨k,hp⟩
theorem finExists {n:Nat} (p:Nat→Prop) (h:∃k,k<n ∧ p k) : ∃k:Fin n,p k.val := by
  obtain ⟨k,hk,hp⟩ := h
  exact ⟨⟨k,hk⟩,hp⟩
theorem natLt (cert:Cert) {n:Nat} (p:Nat→Prop) [DecidablePred p] (h:∃k,k<n ∧ p k) :
    NatFindClean.find p (natExists p h)=(FinFindClean.find (fun i:Fin n=>p i.val) (finExists p h)).val := by
  apply (NatFindPA.eqIff cert p (natExists p h) _).mpr
  refine ⟨spec cert (fun i:Fin n=>p i.val) (finExists p h),?_⟩
  intro m hm hp
  exact min cert (fun i:Fin n=>p i.val) (finExists p h) ⟨m,Nat.lt_trans hm (FinFindClean.find (fun i:Fin n=>p i.val) (finExists p h)).isLt⟩ hm hp
end Peanlib.FinNatFind
#print axioms Peanlib.FinNatFind.bounded
#print axioms Peanlib.FinNatFind.boundedDec
#print axioms Peanlib.FinNatFind.boundedExists
#print axioms Peanlib.FinNatFind.valFind
#print axioms Peanlib.FinNatFind.natExists
#print axioms Peanlib.FinNatFind.finExists
#print axioms Peanlib.FinNatFind.natLt
