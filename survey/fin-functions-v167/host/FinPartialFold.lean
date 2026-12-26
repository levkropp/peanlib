import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps
namespace Peanlib.FinPartialFold
universe u v

theorem takeSuccRead {A:Type u} (l:List A)(i:Nat)(h:i<l.length) : l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact congrArg (a::·) (ih i ((nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr h))))
theorem takeAppendLeftCF {A:Type u}(l r:List A)(i:Nat)(hi:i≤l.length) : (l++r).take i=l.take i := by
  induction l generalizing i with
  | nil=>have e:i=0:=Nat.eq_zero_of_le_zero hi;cases e;rfl
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (a::·) (ih i (Nat.le_of_succ_le_succ hi))
theorem foldrSnocMonoid {M:Type u}[Monoid M](l:List M)(x:M) : (l++[x]).foldr (·*·) 1=l.foldr (·*·) 1*x := by
  induction l with
  | nil=>exact (mul_one x).trans (one_mul x).symm
  | cons a l ih=>exact (congrArg (a*·) ih).trans (mul_assoc _ _ _).symm
theorem foldrSnocAddMonoid {M:Type u}[AddMonoid M](l:List M)(x:M) : (l++[x]).foldr (·+·) 0=l.foldr (·+·) 0+x := by
  induction l with
  | nil=>exact (add_zero x).trans (zero_add x).symm
  | cons a l ih=>exact (congrArg (a+·) ih).trans (add_assoc _ _ _).symm
def partialProdCF {M:Type u}[Monoid M]{n:Nat}(f:Fin n→M)(i:Fin (n+1)) : M := ((List.ofFn f).take i.val).foldr (·*·) 1
def partialSumCF {M:Type u}[AddMonoid M]{n:Nat}(f:Fin n→M)(i:Fin (n+1)) : M := ((List.ofFn f).take i.val).foldr (·+·) 0
theorem ofFnSplitPA {A:Type u}(n:Nat)(f:Fin (n+1)→A) : List.ofFn f=f (zeroAt n)::List.ofFn (fun i:Fin n=>f i.succ) := by
  let r:=List.ofFn (fun i:Fin n=>f i.succ)
  have hr:r.length=n:=ofFnLenCF n _
  have hl:(List.ofFn f).length=n+1:=ofFnLenCF (n+1) f
  have he:(f (zeroAt n)::r).length=n+1:=congrArg Nat.succ hr
  apply basicExtGetPA (shiftC C) (zeroC C) _ _ (hl.trans he.symm)
  intro i hi hj
  have hn:i<n+1:=hl ▸ hi
  cases i with
  | zero=>exact ofFnGetPA (unshiftC C) (n+1) f 0 hi hn
  | succ i=>
    have h0:i<n:=(nLtIff _ _).mp (unshiftC C n i ((nLtIff _ _).mpr hn))
    have h1:i<r.length:=hr.symm ▸ h0
    exact (ofFnGetPA (unshiftC C) (n+1) f (i+1) hi hn).trans (ofFnGetPA (unshiftC C) n (fun i:Fin n=>f i.succ) i h1 h0).symm
section Mul
variable {M:Type u}[Monoid M]{n:Nat}
theorem partialProdZeroCF (f:Fin n→M) : partialProdCF f (zeroAt n)=1 := rfl
theorem exact_partialProd_succ (f:Fin n→M)(j:Fin n) : partialProdCF f j.succ=partialProdCF f j.castSucc*f j := by
  have hi:j.val<(List.ofFn f).length := (ofFnLenCF n f).symm ▸ j.isLt
  have er:=takeSuccRead (List.ofFn f) j.val hi
  have e:=ofFnGetPA (unshiftC C) n f j.val hi j.isLt
  exact (congrArg (fun l:List M=>l.foldr (·*·) 1) er).trans ((foldrSnocMonoid _ _).trans (congrArg (_*·) e))
theorem exact_partialProd_succ' (f:Fin (n+1)→M)(j:Fin (n+1)) : partialProdCF f j.succ=f (zeroAt n)*partialProdCF (fun i:Fin n=>f i.succ) j := by
  exact congrArg (fun l:List M=>(l.take (j.val+1)).foldr (·*·) 1) (ofFnSplitPA n f)
theorem exact_partialProd_init {f:Fin (n+1)→M}(i:Fin (n+1)) : partialProdCF (fun j:Fin n=>f j.castSucc) i=partialProdCF f i.castSucc := by
  let l:=List.ofFn (fun j:Fin n=>f j.castSucc)
  have h:i.val≤l.length:=(ofFnLenCF n _).symm ▸ Nat.le_of_lt_succ i.isLt
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) ((takeAppendLeftCF l [f (Fin.last n)] i.val h).symm.trans (congrArg (fun l:List M=>l.take i.val) (ofFnSnocPA C n f).symm))
end Mul
section Add
variable {M:Type u}[AddMonoid M]{n:Nat}
theorem partialSumZeroCF (f:Fin n→M) : partialSumCF f (zeroAt n)=0 := rfl
theorem exact_partialSum_succ (f:Fin n→M)(j:Fin n) : partialSumCF f j.succ=partialSumCF f j.castSucc+f j := by
  have hi:j.val<(List.ofFn f).length := (ofFnLenCF n f).symm ▸ j.isLt
  have er:=takeSuccRead (List.ofFn f) j.val hi
  have e:=ofFnGetPA (unshiftC C) n f j.val hi j.isLt
  exact (congrArg (fun l:List M=>l.foldr (·+·) 0) er).trans ((foldrSnocAddMonoid _ _).trans (congrArg (_+·) e))
theorem exact_partialSum_succ' (f:Fin (n+1)→M)(j:Fin (n+1)) : partialSumCF f j.succ=f (zeroAt n)+partialSumCF (fun i:Fin n=>f i.succ) j := by
  exact congrArg (fun l:List M=>(l.take (j.val+1)).foldr (·+·) 0) (ofFnSplitPA n f)
theorem exact_partialSum_init {f:Fin (n+1)→M}(i:Fin (n+1)) : partialSumCF (fun j:Fin n=>f j.castSucc) i=partialSumCF f i.castSucc := by
  let l:=List.ofFn (fun j:Fin n=>f j.castSucc)
  have h:i.val≤l.length:=(ofFnLenCF n _).symm ▸ Nat.le_of_lt_succ i.isLt
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) ((takeAppendLeftCF l [f (Fin.last n)] i.val h).symm.trans (congrArg (fun l:List M=>l.take i.val) (ofFnSnocPA C n f).symm))
end Add
theorem exact_partialProd_right_inv {n:Nat}{G:Type u}[grp:Group G](f:Fin n→G)(i:Fin n) : (
    letI : Monoid G := grp.toDivInvMonoid.toMonoid
    letI : Inv G := grp.toDivInvMonoid.toInv
    letI : Mul G := grp.toDivInvMonoid.toMonoid.toMulOneClass.toMul
    (partialProdCF f i.castSucc)⁻¹*partialProdCF f i.succ=f i) := by
  letI : Monoid G := grp.toDivInvMonoid.toMonoid
  letI : Inv G := grp.toDivInvMonoid.toInv
  letI : Mul G := grp.toDivInvMonoid.toMonoid.toMulOneClass.toMul
  let q:=partialProdCF f i.castSucc
  exact (congrArg (q⁻¹*·) (exact_partialProd_succ f i)).trans ((mul_assoc _ _ _).symm.trans ((congrArg (·*f i) (Group.inv_mul_cancel q)).trans (one_mul _)))
theorem exact_partialSum_right_neg {n:Nat}{G:Type u}[grp:AddGroup G](f:Fin n→G)(i:Fin n) : (
    letI : AddMonoid G := grp.toSubNegMonoid.toAddMonoid
    letI : Neg G := grp.toSubNegMonoid.toNeg
    letI : Add G := grp.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
    (-(partialSumCF f i.castSucc)+partialSumCF f i.succ=f i)) := by
  letI : AddMonoid G := grp.toSubNegMonoid.toAddMonoid
  letI : Neg G := grp.toSubNegMonoid.toNeg
  letI : Add G := grp.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAdd
  let q:=partialSumCF f i.castSucc
  exact (congrArg (-q+·) (exact_partialSum_succ f i)).trans ((add_assoc _ _ _).symm.trans ((congrArg (·+f i) (AddGroup.neg_add_cancel q)).trans (zero_add _)))
end Peanlib.FinPartialFold