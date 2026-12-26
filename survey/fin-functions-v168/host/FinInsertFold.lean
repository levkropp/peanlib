import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
import FinBigOpsMore
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinBigOpsMore
namespace Peanlib.FinInsertFold
universe u

theorem belowBound {n:Nat}(p j:Fin (n+1))(h:j<p) : j.val<n := Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)
theorem aboveStrict {n:Nat}(p j:Fin (n+1))(h:j≠p)(hl:¬j<p) : p.val<j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hl) (fun e=>h (Fin.eq_of_val_eq e.symm))
theorem predSplitCF (a:Nat)(h:0<a) : (a-1)+1=a := by cases a with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ a=>rfl
theorem aboveBound {n:Nat}(p j:Fin (n+1))(h:j≠p)(hl:¬j<p) : j.val-1<n := by
  have hp:0<j.val:=Nat.lt_of_le_of_lt (Nat.zero_le p.val) (aboveStrict p j h hl)
  have hs:(j.val-1)+1=j.val:=predSplitCF j.val hp
  exact Nat.lt_of_succ_lt_succ (hs.symm ▸ j.isLt)
def insertMV {A:Type u}{n:Nat}(p:Fin (n+1))(x:A)(f:Fin n→A)(j:Fin (n+1)) : A :=
  if h:j=p then x else if hl:j<p then f ⟨j.val,belowBound p j hl⟩ else f ⟨j.val-1,aboveBound p j h hl⟩
theorem insertSame {A:Type u}{n:Nat}(p:Fin (n+1))(x:A)(f:Fin n→A) : insertMV p x f p=x := dif_pos rfl
theorem insertAbove {A:Type u}{n:Nat}(p:Fin (n+1))(x:A)(f:Fin n→A)(i:Fin n) : insertMV p x f (p.succAbove i)=f i := by
  by_cases h:i.castSucc<p
  · have e:p.succAbove i=i.castSucc:=if_pos h
    rw [e]
    have ne:i.castSucc≠p:=fun he=>Nat.lt_irrefl _ (he ▸ h)
    unfold insertMV
    rw [dif_neg ne,dif_pos h]
    rfl
  · have e:p.succAbove i=i.succ:=if_neg h
    rw [e]
    have he:p<i.succ:=Nat.lt_succ_of_le (Nat.le_of_not_gt h)
    have ne:i.succ≠p:=fun ee=>Nat.lt_irrefl _ (ee ▸ he)
    have hn:¬i.succ<p:=fun hl=>Nat.lt_irrefl _ (Nat.lt_trans he hl)
    unfold insertMV
    rw [dif_neg ne,dif_neg hn]
    rfl


def belowIndex {n:Nat}(p j:Fin (n+1))(h:j<p) : Fin n := ⟨j.val,belowBound p j h⟩
def aboveIndex {n:Nat}(p j:Fin (n+1))(h:p<j) : Fin n := ⟨j.val-1,aboveBound p j (fun e=>Nat.lt_irrefl _ (e ▸ h)) (fun e=>Nat.lt_irrefl _ (Nat.lt_trans h e))⟩
theorem belowEq {n:Nat}(p j:Fin (n+1))(h:j<p) : p.succAbove (belowIndex p j h)=j := if_pos h
theorem aboveEq {n:Nat}(p j:Fin (n+1))(h:p<j) : p.succAbove (aboveIndex p j h)=j := by
  have split := predSplitCF j.val (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)
  have hval' : p.val<(j.val-1)+1 := Eq.mpr (congrArg (fun z=>p.val<z) split) h
  have hi : p.val≤j.val-1 := Nat.le_of_lt_succ hval'
  unfold Fin.succAbove
  rw [if_neg (show ¬(aboveIndex p j h).castSucc<p from Nat.not_lt_of_ge hi)]
  exact Fin.eq_of_val_eq split
def insertDepCF {n:Nat} {A:Fin (n+1)→Sort u} (p:Fin (n+1)) (x:A p) (f:∀ i:Fin n,A (p.succAbove i)) (j:Fin (n+1)) : A j :=
  if h:j=p then Eq.rec x h.symm
  else if hl:j<p then (belowEq p j hl) ▸ f (belowIndex p j hl)
  else (aboveEq p j (aboveStrict p j h hl)) ▸ f (aboveIndex p j (aboveStrict p j h hl))
theorem constRecCF {I:Type} {i j:I}(e:i=j){A:Type u}(x:A) : Eq.rec (motive:=fun _ _=>A) x e=x := by cases e;rfl
theorem insertDepView {A:Type u}{n:Nat}(p:Fin (n+1))(x:A)(f:Fin n→A)(j:Fin (n+1)) : insertDepCF (A:=fun _=>A) p x f j=insertMV p x f j := by
  unfold insertDepCF insertMV
  by_cases h:j=p
  · rw [dif_pos h,dif_pos h];exact constRecCF h.symm x
  · rw [dif_neg h,dif_neg h]
    by_cases hl:j<p
    · rw [dif_pos hl,dif_pos hl];exact constRecCF _ _
    · rw [dif_neg hl,dif_neg hl];exact constRecCF _ _
theorem exact_prod_insertNth {M:Type u}[CommMonoid M]{n:Nat}(i:Fin (n+1))(x:M)(p:Fin n→M) : finiteProdCF (insertDepCF (A:=fun _=>M) i x p)=x*finiteProdCF p :=
  (prodCongr _ _ (insertDepView i x p)).trans ((prodAbove (insertMV i x p) i).trans (congr2 (·*·) (insertSame i x p) (prodCongr _ _ (insertAbove i x p))))
theorem exact_sum_insertNth {M:Type u}[AddCommMonoid M]{n:Nat}(i:Fin (n+1))(x:M)(p:Fin n→M) : finiteSumCF (insertDepCF (A:=fun _=>M) i x p)=x+finiteSumCF p :=
  (sumCongr _ _ (insertDepView i x p)).trans ((sumAbove (insertMV i x p) i).trans (congr2 (·+·) (insertSame i x p) (sumCongr _ _ (insertAbove i x p))))

theorem exact_prod_insertNth_go {M:Type u}[CommMonoid M] (n i:Nat)(h:i<n+1)(x:M)(p:Fin n→M) : finiteProdCF (insertDepCF (A:=fun _=>M) ⟨i,h⟩ x p)=x*finiteProdCF p := exact_prod_insertNth ⟨i,h⟩ x p
theorem exact_sum_insertNth_go {M:Type u}[AddCommMonoid M] (n i:Nat)(h:i<n+1)(x:M)(p:Fin n→M) : finiteSumCF (insertDepCF (A:=fun _=>M) ⟨i,h⟩ x p)=x+finiteSumCF p := exact_sum_insertNth ⟨i,h⟩ x p
universe v
theorem exact_prod_univ_two' {A:Type u}{M:Type v}[CommMonoid M](f:A→M)(a b:A) : finiteProdCF (fun i:Fin 2=>f (vTwo a b i))=f a*f b := exact_prod_univ_two _
theorem exact_sum_univ_two' {A:Type u}{M:Type v}[AddCommMonoid M](f:A→M)(a b:A) : finiteSumCF (fun i:Fin 2=>f (vTwo a b i))=f a+f b := exact_sum_univ_two _
theorem exact_List_prod_ofFn {M:Type u}[CommMonoid M]{n:Nat}{f:Fin n→M} : (List.ofFn f).foldr (·*·) 1=finiteProdCF f := exact_prod_ofFn f
theorem exact_List_sum_ofFn {M:Type u}[AddCommMonoid M]{n:Nat}{f:Fin n→M} : (List.ofFn f).foldr (·+·) 0=finiteSumCF f := exact_sum_ofFn f
end Peanlib.FinInsertFold