import CastMapPrimePort
import Mathlib.Order.SuccPred.Limit
namespace Peanlib.CloudPrelimitFinite
open Order Function
universe u
variable {T:Type u}
private theorem iterRightCF (g:T→T) (n:Nat) (x:T) :
    g^[n.succ] x=g (g^[n] x) :=
  Peanlib.CloudNatCastMapPrime.propagate (fun k=>∀ x:T,g^[k.succ] x=g (g^[k] x))
    (fun _=>rfl) (fun k ih x=>ih (g x)) n x
section Succ
variable {a:T} [Preorder T] [SuccOrder T] [IsSuccArchimedean T] [NoMaxOrder T]
private theorem coverSuccCF (x:T) : x ⋖ succ x := by
  constructor
  · apply (lt_iff_le_not_ge).mpr
    refine ⟨SuccOrder.le_succ x,?_⟩
    intro h
    have hmax:=SuccOrder.max_of_succ_le h
    obtain ⟨z,hz⟩:=NoMaxOrder.exists_gt x
    exact (not_le_of_gt hz) (hmax (le_of_lt hz))
  · intro c hxc hc
    exact (not_le_of_gt hc) (SuccOrder.succ_le_of_lt hxc)
theorem prelimitMin (h:IsSuccPrelimit a) : IsMin a := by
  intro b hb
  obtain ⟨n,e⟩:=IsSuccArchimedean.exists_succ_iterate_of_le hb
  cases n with
  | zero=>exact le_of_eq e.symm
  | succ n=>
    have e':succ (succ^[n] b)=a := (iterRightCF succ n b).symm.trans e
    exact False.elim (h (succ^[n] b) (e' ▸ coverSuccCF (succ^[n] b)))
theorem prelimitMinIff : IsSuccPrelimit a↔IsMin a :=
  ⟨prelimitMin,fun h b hb=>(not_le_of_gt hb.1) (h (le_of_lt hb.1))⟩
theorem noSuccLimit : ¬IsSuccLimit a := fun h=>h.not_isMin (prelimitMin h.isSuccPrelimit)
theorem noSuccPrelimit [NoMinOrder T] : ¬IsSuccPrelimit a := by
  intro h
  obtain ⟨b,hb⟩:=NoMinOrder.exists_lt a
  exact (not_le_of_gt hb) (prelimitMin h (le_of_lt hb))
end Succ
section Pred
variable {a:T} [Preorder T] [PredOrder T] [IsPredArchimedean T] [NoMinOrder T]
private theorem coverPredCF (x:T) : pred x ⋖ x := by
  constructor
  · apply (lt_iff_le_not_ge).mpr
    refine ⟨PredOrder.pred_le x,?_⟩
    intro h
    have hmin:=PredOrder.min_of_le_pred h
    obtain ⟨z,hz⟩:=NoMinOrder.exists_lt x
    exact (not_le_of_gt hz) (hmin (le_of_lt hz))
  · intro c hpc hcx
    exact (not_le_of_gt hpc) (PredOrder.le_pred_of_lt hcx)
theorem prelimitMax (h:IsPredPrelimit a) : IsMax a := by
  intro b hb
  obtain ⟨n,e⟩:=IsPredArchimedean.exists_pred_iterate_of_le hb
  cases n with
  | zero=>exact le_of_eq e
  | succ n=>
    have e':pred (pred^[n] b)=a := (iterRightCF pred n b).symm.trans e
    exact False.elim (h (pred^[n] b) (e' ▸ coverPredCF (pred^[n] b)))
theorem prelimitMaxIff : IsPredPrelimit a↔IsMax a :=
  ⟨prelimitMax,fun h b hb=>(not_le_of_gt hb.1) (h (le_of_lt hb.1))⟩
theorem noPredLimit : ¬IsPredLimit a := fun h=>h.not_isMax (prelimitMax h.isPredPrelimit)
theorem noPredPrelimit [NoMaxOrder T] : ¬IsPredPrelimit a := by
  intro h
  obtain ⟨b,hb⟩:=NoMaxOrder.exists_gt a
  exact (not_le_of_gt hb) (prelimitMax h (le_of_lt hb))
end Pred
end Peanlib.CloudPrelimitFinite
#print axioms Peanlib.CloudPrelimitFinite.prelimitMin
#print axioms Peanlib.CloudPrelimitFinite.prelimitMinIff
#print axioms Peanlib.CloudPrelimitFinite.noSuccLimit
#print axioms Peanlib.CloudPrelimitFinite.noSuccPrelimit
#print axioms Peanlib.CloudPrelimitFinite.prelimitMax
#print axioms Peanlib.CloudPrelimitFinite.prelimitMaxIff
#print axioms Peanlib.CloudPrelimitFinite.noPredLimit
#print axioms Peanlib.CloudPrelimitFinite.noPredPrelimit
