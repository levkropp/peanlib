import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps
namespace Peanlib.FinBigOpsMore
universe u v
section Mul
variable {M:Type u} [CommMonoid M]
theorem prodSplit {a b:Nat} (f:Fin (a+b)→M) : finiteProdCF f=finiteProdCF (fun i:Fin a=>f (Fin.castAdd b i))*finiteProdCF (fun i:Fin b=>f (Fin.natAdd a i)) := by
  induction b with
  | zero => exact (prodCongr f (fun i:Fin a=>f (Fin.castAdd 0 i)) (fun i=>rfl)).trans ((mul_one _).symm.trans (congrArg (_*·) (exact_prod_univ_zero _).symm))
  | succ b ih =>
    have e1 : finiteProdCF (fun i:Fin a=>f ((Fin.castAdd b i).castSucc))=finiteProdCF (fun i:Fin a=>f (Fin.castAdd (b+1) i)) := prodCongr _ _ (fun i=>rfl)
    have e2 : finiteProdCF (fun i:Fin b=>f ((Fin.natAdd a i).castSucc))=finiteProdCF (fun i:Fin b=>f (Fin.natAdd a i.castSucc)) := prodCongr _ _ (fun i=>rfl)
    calc
      _=finiteProdCF (fun i:Fin (a+b)=>f i.castSucc)*f (Fin.last (a+b)) := prodLast f
      _=(finiteProdCF (fun i:Fin a=>f ((Fin.castAdd b i).castSucc))*finiteProdCF (fun i:Fin b=>f ((Fin.natAdd a i).castSucc)))*f (Fin.last (a+b)) := congrArg (·*f (Fin.last (a+b))) (ih _)
      _=(finiteProdCF (fun i:Fin a=>f (Fin.castAdd (b+1) i))*finiteProdCF (fun i:Fin b=>f (Fin.natAdd a i.castSucc)))*f (Fin.last (a+b)) := congrArg (·*f (Fin.last (a+b))) (congr2 (·*·) e1 e2)
      _=finiteProdCF (fun i:Fin a=>f (Fin.castAdd (b+1) i))*(finiteProdCF (fun i:Fin b=>f (Fin.natAdd a i.castSucc))*f (Fin.last (a+b))) := mul_assoc _ _ _
      _=_ := congrArg (_*·) (prodLast (fun i:Fin (b+1)=>f (Fin.natAdd a i))).symm
theorem exact_prod_univ_add {a b:Nat} (f:Fin (a+b)→M) : finiteProdCF f=finiteProdCF (fun i:Fin a=>f (Fin.castAdd b i))*finiteProdCF (fun i:Fin b=>f (Fin.natAdd a i)) := prodSplit f
theorem exact_prod_trunc {a b:Nat} (f:Fin (a+b)→M) (hf:∀ j:Fin b,f (Fin.natAdd a j)=1) : finiteProdCF f=finiteProdCF (fun i:Fin a=>f (Fin.castAdd b i)) := (prodSplit f).trans ((congrArg (_*·) (prodAllOne _ hf)).trans (mul_one _))
theorem exact_prod_congr' {a b:Nat} (f:Fin b→M) (h:a=b) : finiteProdCF (fun i:Fin a=>f (i.cast h))=finiteProdCF f := by
  cases h;exact prodCongr _ _ (fun i=>rfl)

def snocMV {A:Type u} {n:Nat}(p:Fin n→A)(x:A)(i:Fin (n+1)) : A := if h:i.val<n then p ⟨i.val,h⟩ else x
theorem snocMVCast {A:Type u} {n:Nat}(p:Fin n→A)(x:A)(i:Fin n) : snocMV p x i.castSucc=p i := dif_pos i.isLt
theorem snocMVLast {A:Type u} {n:Nat}(p:Fin n→A)(x:A) : snocMV p x (Fin.last n)=x := dif_neg (Nat.lt_irrefl n)
theorem exact_prod_snoc {n:Nat}(x:M)(p:Fin n→M) : finiteProdCF (snocMV p x)=finiteProdCF p*x := (prodLast (snocMV p x)).trans (congr2 (·*·) (prodCongr _ _ (snocMVCast p x)) (snocMVLast p x))
theorem aboveLast {n:Nat} (i:Fin n) : (Fin.last n).succAbove i=i.castSucc := if_pos i.isLt
theorem aboveCastCast {n:Nat} (p:Fin (n+1)) (i:Fin n) : p.castSucc.succAbove i.castSucc=(p.succAbove i).castSucc := by
  unfold Fin.succAbove
  by_cases h:i.castSucc<p
  · rw [if_pos h,if_pos (show i.castSucc.castSucc<p.castSucc from h)] <;> rfl
  · rw [if_neg h,if_neg (show ¬i.castSucc.castSucc<p.castSucc from h)] <;> rfl
theorem aboveCastLast {n:Nat}(p:Fin (n+1)) : p.castSucc.succAbove (Fin.last n)=Fin.last (n+1) := by
  unfold Fin.succAbove
  exact if_neg (show ¬(Fin.last n).castSucc<p.castSucc from Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt))
theorem prodAbove {n:Nat} (f:Fin (n+1)→M) (p:Fin (n+1)) : finiteProdCF f=f p*finiteProdCF (fun i:Fin n=>f (p.succAbove i)) := by
  induction n with
  | zero =>
    have ep:p=zeroAt 0:=Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.isLt))
    exact (exact_prod_univ_one f).trans ((congrArg f ep.symm).trans ((mul_one _).symm.trans (congrArg (_*·) (exact_prod_univ_zero _).symm)))
  | succ n ih =>
    by_cases h:p.val<n+1
    · let q:Fin (n+1):=⟨p.val,h⟩
      have ep:p=q.castSucc:=Fin.eq_of_val_eq rfl
      rw [ep]
      have left:=ih (fun i:Fin (n+1)=>f i.castSucc) q
      have inside:finiteProdCF (fun i:Fin n=>f ((q.succAbove i).castSucc))=finiteProdCF (fun i:Fin n=>f (q.castSucc.succAbove i.castSucc)) := prodCongr _ _ (fun i=>congrArg f (aboveCastCast q i).symm)
      calc
        _=finiteProdCF (fun i:Fin (n+1)=>f i.castSucc)*f (Fin.last (n+1)) := prodLast f
        _=(f q.castSucc*finiteProdCF (fun i:Fin n=>f ((q.succAbove i).castSucc)))*f (Fin.last (n+1)) := congrArg (·*f (Fin.last (n+1))) left
        _=f q.castSucc*(finiteProdCF (fun i:Fin n=>f (q.castSucc.succAbove i.castSucc))*f (q.castSucc.succAbove (Fin.last n))) := (mul_assoc _ _ _).trans (congrArg (_*·) (congr2 (·*·) inside (congrArg f (aboveCastLast q).symm)))
        _=_ := congrArg (_*·) (prodLast (fun i:Fin (n+1)=>f (q.castSucc.succAbove i))).symm
    · have ep:p=Fin.last (n+1):=Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ p.isLt) (Nat.le_of_not_gt h))
      rw [ep]
      exact (prodLast f).trans ((mul_comm _ _).trans (congrArg (_*·) (prodCongr _ _ (fun i=>congrArg f (aboveLast i).symm))))
theorem exact_prod_univ_succAbove {n:Nat}(f:Fin (n+1)→M)(p:Fin (n+1)) : finiteProdCF f=f p*finiteProdCF (fun i:Fin n=>f (p.succAbove i)) := prodAbove f p
theorem exact_mul_prod_removeNth {n:Nat}(i:Fin (n+1))(f:Fin (n+1)→M) : f i*finiteProdCF (fun j:Fin n=>f (i.succAbove j))=finiteProdCF f := (prodAbove f i).symm
end Mul
section Add
variable {M:Type u} [AddCommMonoid M]
theorem sumSplit {a b:Nat} (f:Fin (a+b)→M) : finiteSumCF f=finiteSumCF (fun i:Fin a=>f (Fin.castAdd b i))+finiteSumCF (fun i:Fin b=>f (Fin.natAdd a i)) := by
  induction b with
  | zero => exact (sumCongr f (fun i:Fin a=>f (Fin.castAdd 0 i)) (fun i=>rfl)).trans ((add_zero _).symm.trans (congrArg (_+·) (exact_sum_univ_zero _).symm))
  | succ b ih =>
    have e1 : finiteSumCF (fun i:Fin a=>f ((Fin.castAdd b i).castSucc))=finiteSumCF (fun i:Fin a=>f (Fin.castAdd (b+1) i)) := sumCongr _ _ (fun i=>rfl)
    have e2 : finiteSumCF (fun i:Fin b=>f ((Fin.natAdd a i).castSucc))=finiteSumCF (fun i:Fin b=>f (Fin.natAdd a i.castSucc)) := sumCongr _ _ (fun i=>rfl)
    calc
      _=finiteSumCF (fun i:Fin (a+b)=>f i.castSucc)+f (Fin.last (a+b)) := sumLast f
      _=(finiteSumCF (fun i:Fin a=>f ((Fin.castAdd b i).castSucc))+finiteSumCF (fun i:Fin b=>f ((Fin.natAdd a i).castSucc)))+f (Fin.last (a+b)) := congrArg (·+f (Fin.last (a+b))) (ih _)
      _=(finiteSumCF (fun i:Fin a=>f (Fin.castAdd (b+1) i))+finiteSumCF (fun i:Fin b=>f (Fin.natAdd a i.castSucc)))+f (Fin.last (a+b)) := congrArg (·+f (Fin.last (a+b))) (congr2 (·+·) e1 e2)
      _=finiteSumCF (fun i:Fin a=>f (Fin.castAdd (b+1) i))+(finiteSumCF (fun i:Fin b=>f (Fin.natAdd a i.castSucc))+f (Fin.last (a+b))) := add_assoc _ _ _
      _=_ := congrArg (_+·) (sumLast (fun i:Fin (b+1)=>f (Fin.natAdd a i))).symm
theorem exact_sum_univ_add {a b:Nat} (f:Fin (a+b)→M) : finiteSumCF f=finiteSumCF (fun i:Fin a=>f (Fin.castAdd b i))+finiteSumCF (fun i:Fin b=>f (Fin.natAdd a i)) := sumSplit f
theorem exact_sum_trunc {a b:Nat} (f:Fin (a+b)→M) (hf:∀ j:Fin b,f (Fin.natAdd a j)=0) : finiteSumCF f=finiteSumCF (fun i:Fin a=>f (Fin.castAdd b i)) := (sumSplit f).trans ((congrArg (_+·) (sumAllOne _ hf)).trans (add_zero _))
theorem exact_sum_congr' {a b:Nat} (f:Fin b→M) (h:a=b) : finiteSumCF (fun i:Fin a=>f (i.cast h))=finiteSumCF f := by
  cases h;exact sumCongr _ _ (fun i=>rfl)

theorem exact_sum_snoc {n:Nat}(x:M)(p:Fin n→M) : finiteSumCF (snocMV p x)=finiteSumCF p+x := (sumLast (snocMV p x)).trans (congr2 (·+·) (sumCongr _ _ (snocMVCast p x)) (snocMVLast p x))
theorem sumAbove {n:Nat} (f:Fin (n+1)→M) (p:Fin (n+1)) : finiteSumCF f=f p+finiteSumCF (fun i:Fin n=>f (p.succAbove i)) := by
  induction n with
  | zero =>
    have ep:p=zeroAt 0:=Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.isLt))
    exact (exact_sum_univ_one f).trans ((congrArg f ep.symm).trans ((add_zero _).symm.trans (congrArg (_+·) (exact_sum_univ_zero _).symm)))
  | succ n ih =>
    by_cases h:p.val<n+1
    · let q:Fin (n+1):=⟨p.val,h⟩
      have ep:p=q.castSucc:=Fin.eq_of_val_eq rfl
      rw [ep]
      have left:=ih (fun i:Fin (n+1)=>f i.castSucc) q
      have inside:finiteSumCF (fun i:Fin n=>f ((q.succAbove i).castSucc))=finiteSumCF (fun i:Fin n=>f (q.castSucc.succAbove i.castSucc)) := sumCongr _ _ (fun i=>congrArg f (aboveCastCast q i).symm)
      calc
        _=finiteSumCF (fun i:Fin (n+1)=>f i.castSucc)+f (Fin.last (n+1)) := sumLast f
        _=(f q.castSucc+finiteSumCF (fun i:Fin n=>f ((q.succAbove i).castSucc)))+f (Fin.last (n+1)) := congrArg (·+f (Fin.last (n+1))) left
        _=f q.castSucc+(finiteSumCF (fun i:Fin n=>f (q.castSucc.succAbove i.castSucc))+f (q.castSucc.succAbove (Fin.last n))) := (add_assoc _ _ _).trans (congrArg (_+·) (congr2 (·+·) inside (congrArg f (aboveCastLast q).symm)))
        _=_ := congrArg (_+·) (sumLast (fun i:Fin (n+1)=>f (q.castSucc.succAbove i))).symm
    · have ep:p=Fin.last (n+1):=Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ p.isLt) (Nat.le_of_not_gt h))
      rw [ep]
      exact (sumLast f).trans ((add_comm _ _).trans (congrArg (_+·) (sumCongr _ _ (fun i=>congrArg f (aboveLast i).symm))))
theorem exact_sum_univ_succAbove {n:Nat}(f:Fin (n+1)→M)(p:Fin (n+1)) : finiteSumCF f=f p+finiteSumCF (fun i:Fin n=>f (p.succAbove i)) := sumAbove f p
theorem exact_add_sum_removeNth {n:Nat}(i:Fin (n+1))(f:Fin (n+1)→M) : f i+finiteSumCF (fun j:Fin n=>f (i.succAbove j))=finiteSumCF f := (sumAbove f i).symm

end Add
end Peanlib.FinBigOpsMore