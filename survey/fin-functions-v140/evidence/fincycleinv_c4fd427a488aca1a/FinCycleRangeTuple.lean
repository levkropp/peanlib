import FinCycleRangeInverse
import FinTupleInsert
import FinTupleCons
namespace Peanlib.CycleRangeTuple
open Peanlib.CycleRangeCF Peanlib.CycleRangeExact Peanlib.CycleRangeInverse
open Peanlib.FinTupleInsert Peanlib.FinTupleCons
universe u
private theorem insertSelf {n:Nat} {α:Type u} (p:Fin (n+1)) (a:α) (x:Fin n→α) :
    insertCF (α:=fun _=>α) p a x p=a := by
  unfold insertCF
  rw [dif_pos rfl]
private theorem insertAboveNative {n:Nat} {α:Type u} (p:Fin (n+1)) (a:α) (x:Fin n→α) (j:Fin n) :
    insertCF (α:=fun _=>α) p a x (aboveCF p j)=x j := by
  by_cases h:j.val<p.val
  · have hb : (aboveCF p j).val<p.val := by unfold aboveCF; rw [if_pos h]; exact h
    have ne : aboveCF p j≠p := fun e=>Nat.lt_irrefl _ (congrArg Fin.val e ▸ hb)
    unfold insertCF
    rw [dif_neg ne,dif_pos (show aboveCF p j < p from hb)]
    have eqj : belowIndex p (aboveCF p j) hb=j := by
      apply Fin.eq_of_val_eq
      change (aboveCF p j).val=j.val
      unfold aboveCF
      rw [if_pos h]
    exact transportIndex (α:=fun _=>α) p x eqj (belowEq p (aboveCF p j) hb)
  · have hp : p.val≤j.val := Nat.le_of_not_lt h
    have hb : p.val<(aboveCF p j).val := by unfold aboveCF; rw [if_neg h]; exact Nat.lt_succ_of_le hp
    have ne : aboveCF p j≠p := fun e=>Nat.lt_irrefl _ (congrArg Fin.val e ▸ hb)
    have nh : ¬ (aboveCF p j).val < p.val := Nat.not_lt_of_ge (Nat.le_of_lt hb)
    unfold insertCF
    rw [dif_neg ne,dif_neg (show ¬aboveCF p j < p from nh)]
    have eqj : aboveIndex p (aboveCF p j) (aboveOfNe p (aboveCF p j) ne nh)=j := by
      apply Fin.eq_of_val_eq
      change (aboveCF p j).val-1=j.val
      unfold aboveCF
      rw [if_neg h]
      rfl
    exact transportIndex (α:=fun _=>α) p x eqj (aboveEq p (aboveCF p j) (aboveOfNe p (aboveCF p j) ne nh))
theorem insertBack (c:Cert2) {n:Nat} {α:Type u} (p:Fin (n+1)) (a:α) (x:Fin n→α) (j:Fin (n+1)) :
    insertCF (α:=fun _=>α) p a x (cycleBackCF p j)=consCF (α:=fun _=>α) a x j := by
  obtain ⟨j,hj⟩ := j
  cases j with
  | zero =>
    have e : (⟨0,hj⟩:Fin (n+1))=Peanlib.CycleRangeExact.zeroCF p := Fin.eq_of_val_eq (zeroVal (base c) p).symm
    change insertCF (α:=fun _=>α) p a x (cycleBackCF p ⟨0,hj⟩)=a
    rw [e,inverseZero c]
    exact insertSelf p a x
  | succ j =>
    let k : Fin n := ⟨j,Nat.lt_of_succ_lt_succ hj⟩
    change insertCF (α:=fun _=>α) p a x (cycleBackCF p k.succ)=x k
    rw [inverseSucc c]
    exact insertAboveNative p a x k
theorem consForward (c:Cert2) {n:Nat} {α:Type u} (a:α) (x:Fin n→α) (p j:Fin (n+1)) :
    consCF (α:=fun _=>α) a x (cycleFwdCF p j)=insertCF (α:=fun _=>α) p a x j := by
  have e : cycleBackCF p (cycleFwdCF p j)=j := Fin.eq_of_val_eq
    (inj c (cycleBackGraphCF p (cycleFwdCF p j)) (cycleGraphCF p j))
  have h := insertBack c p a x (cycleFwdCF p j)
  rw [e] at h
  exact h.symm
end Peanlib.CycleRangeTuple
#print axioms Peanlib.CycleRangeTuple.insertBack
#print axioms Peanlib.CycleRangeTuple.consForward