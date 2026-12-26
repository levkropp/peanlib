import FinPartialFold
open Peanlib.FinBigOps Peanlib.FinPartialFold
namespace Peanlib.FinContractPartial
universe u
set_option maxHeartbeats 0

theorem aboveLt {n:Nat}(j:Fin (n+1))(k:Fin n)(h:k.val<j.val) : j.succAbove k=k.castSucc := by
  unfold Fin.succAbove
  exact if_pos h

theorem aboveGe {n:Nat}(j:Fin (n+1))(k:Fin n)(h:j.val≤k.val) : j.succAbove k=k.succ := by
  unfold Fin.succAbove
  exact if_neg (Nat.not_lt_of_ge h)

theorem contractLt {n:Nat}{A:Sort u}(j:Fin (n+1))(op:A→A→A)(g:Fin (n+1)→A)(k:Fin n)(h:k.val<j.val) : j.contractNth op g k=g k.castSucc := by
  unfold Fin.contractNth
  exact if_pos h

theorem contractEq {n:Nat}{A:Sort u}(j:Fin (n+1))(op:A→A→A)(g:Fin (n+1)→A)(k:Fin n)(h:k.val=j.val) : j.contractNth op g k=op (g k.castSucc) (g k.succ) := by
  unfold Fin.contractNth
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_eq h.symm)),if_pos h]

theorem contractGt {n:Nat}{A:Sort u}(j:Fin (n+1))(op:A→A→A)(g:Fin (n+1)→A)(k:Fin n)(h:j.val<k.val) : j.contractNth op g k=g k.succ := by
  unfold Fin.contractNth
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt h)),if_neg (fun e=>Nat.ne_of_lt h e.symm)]

theorem exact_inv_partialProd_mul_eq_contractNth {n:Nat}{G:Type u}[grp:Group G](g:Fin (n+1)→G)(j:Fin (n+1))(k:Fin n) : (
    letI : Monoid G := grp.toDivInvMonoid.toMonoid
    letI : Inv G := grp.toDivInvMonoid.toInv
    letI : Mul G := grp.toDivInvMonoid.toMonoid.toMulOneClass.toMul
    (partialProdCF g (j.succ.succAbove k.castSucc))⁻¹ * partialProdCF g (j.succAbove k).succ = j.contractNth (·*·) g k) := by
  letI : Monoid G := grp.toDivInvMonoid.toMonoid
  letI : Inv G := grp.toDivInvMonoid.toInv
  letI : Mul G := grp.toDivInvMonoid.toMonoid.toMulOneClass.toMul
  by_cases h:k.val<j.val
  · rw [aboveLt j k h,aboveLt j.succ k.castSucc (Nat.lt_succ_of_lt h),contractLt j _ g k h]
    exact exact_partialProd_right_inv g k.castSucc
  · by_cases e:k.val=j.val
    · have h' : k.val<j.val+1 := e.symm ▸ Nat.lt_succ_self k.val
      rw [aboveGe j k (Nat.le_of_eq e.symm),aboveLt j.succ k.castSucc h',contractEq j _ g k e]
      rw [exact_partialProd_succ g k.succ]
      change (partialProdCF g k.castSucc.castSucc)⁻¹ * (partialProdCF g k.castSucc.succ * g k.succ) = g k.castSucc*g k.succ
      exact (mul_assoc _ _ _).symm.trans (congrArg (·*g k.succ) (exact_partialProd_right_inv g k.castSucc))
    · have h' : j.val<k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun q=>e q.symm)
      rw [aboveGe j k (Nat.le_of_lt h'),aboveGe j.succ k.castSucc (Nat.succ_le_of_lt h'),contractGt j _ g k h']
      exact exact_partialProd_right_inv g k.succ

theorem exact_neg_partialSum_add_eq_contractNth {n:Nat}{G:Type u}[grp:AddGroup G](g:Fin (n+1)→G)(j:Fin (n+1))(k:Fin n) : (
    letI : AddMonoid G := grp.toSubNegMonoid.toAddMonoid
    letI : Neg G := grp.toSubNegMonoid.toNeg
    letI : Add G := grp.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
    (-(partialSumCF g (j.succ.succAbove k.castSucc)) + partialSumCF g (j.succAbove k).succ = j.contractNth (·+·) g k)) := by
  letI : AddMonoid G := grp.toSubNegMonoid.toAddMonoid
  letI : Neg G := grp.toSubNegMonoid.toNeg
  letI : Add G := grp.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
  by_cases h:k.val<j.val
  · rw [aboveLt j k h,aboveLt j.succ k.castSucc (Nat.lt_succ_of_lt h),contractLt j _ g k h]
    exact exact_partialSum_right_neg g k.castSucc
  · by_cases e:k.val=j.val
    · have h' : k.val<j.val+1 := e.symm ▸ Nat.lt_succ_self k.val
      rw [aboveGe j k (Nat.le_of_eq e.symm),aboveLt j.succ k.castSucc h',contractEq j _ g k e]
      rw [exact_partialSum_succ g k.succ]
      change -(partialSumCF g k.castSucc.castSucc) + (partialSumCF g k.castSucc.succ + g k.succ) = g k.castSucc+g k.succ
      exact (add_assoc _ _ _).symm.trans (congrArg (·+g k.succ) (exact_partialSum_right_neg g k.castSucc))
    · have h' : j.val<k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun q=>e q.symm)
      rw [aboveGe j k (Nat.le_of_lt h'),aboveGe j.succ k.castSucc (Nat.succ_le_of_lt h'),contractGt j _ g k h']
      exact exact_partialSum_right_neg g k.succ
end Peanlib.FinContractPartial
#print axioms Peanlib.FinContractPartial.exact_inv_partialProd_mul_eq_contractNth
#print axioms Peanlib.FinContractPartial.exact_neg_partialSum_add_eq_contractNth
