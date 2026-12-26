import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.FinBigOps
universe u v
abbrev C := Replay.exportedNegative
theorem congr2 {A : Type u} {B : Type v} {C : Type u} (f:A→B→C) {a a' : A} {b b' : B} (h:a=a') (k:b=b') : f a b = f a' b' := by cases h;cases k;rfl
section Mul
variable {M : Type u} [CommMonoid M] {n : Nat}
theorem prodViaOfFn (f : Fin n → M) : finiteProdCF f = (List.ofFn f).foldr (·*·) 1 := (finProdNativePA C n f).symm.trans (finProdOfFnPA C n f)
theorem prodCongr (f g : Fin n → M) (h : ∀ i, f i=g i) : finiteProdCF f=finiteProdCF g :=
  (prodViaOfFn f).trans ((congrArg (fun l:List M => l.foldr (·*·) 1) (ofFnPointwisePA (shiftC C) (unshiftC C) (zeroC C) n f g h)).trans (prodViaOfFn g).symm)
theorem prodSucc (f : Fin (n+1) → M) : finiteProdCF f=f (zeroAt n)*finiteProdCF (fun i:Fin n=>f i.succ) := by
  calc
    _=(List.ofFn f).foldr (·*·) 1 := prodViaOfFn f
    _=f (zeroAt n)*(List.ofFn (fun i:Fin n=>f i.succ)).foldr (·*·) 1 := congrArg (fun l:List M=>l.foldr (·*·) 1) (ofFnSuccCF f)
    _=_ := congrArg (f (zeroAt n)*·) (prodViaOfFn (fun i:Fin n=>f i.succ)).symm
theorem prodLast (f : Fin (n+1) → M) : finiteProdCF f=finiteProdCF (fun i:Fin n=>f i.castSucc)*f (Fin.last n) := by
  calc
    _=(List.ofFn f).foldr (·*·) 1 := prodViaOfFn f
    _=((List.ofFn (fun i:Fin n=>f i.castSucc))++[f (Fin.last n)]).foldr (·*·) 1 := congrArg (fun l:List M=>l.foldr (·*·) 1) (ofFnSnocPA C n f)
    _=(List.ofFn (fun i:Fin n=>f i.castSucc)).foldr (·*·) 1*f (Fin.last n) := foldrSnocMulCF _ _
    _=_ := congrArg (·*f (Fin.last n)) (prodViaOfFn (fun i:Fin n=>f i.castSucc)).symm
theorem exact_prod_ofFn (f:Fin n→M) : (List.ofFn f).foldr (·*·) 1=finiteProdCF f := (prodViaOfFn f).symm
theorem exact_prod_univ_def (f:Fin n→M) : finiteProdCF f=((List.finRange n).map f).foldr (·*·) 1 := (prodViaOfFn f).trans (congrArg (fun l:List M=>l.foldr (·*·) 1) (finRangeOfFnMapPA (shiftC C) (unshiftC C) (zeroC C) n f))
theorem exact_prod_univ_zero (f:Fin 0→M) : finiteProdCF f=1 := (prodViaOfFn f)
theorem exact_prod_univ_succ (f:Fin (n+1)→M) : finiteProdCF f=f (zeroAt n)*finiteProdCF (fun i:Fin n=>f i.succ) := prodSucc f
theorem exact_prod_univ_castSucc (f:Fin (n+1)→M) : finiteProdCF f=finiteProdCF (fun i:Fin n=>f i.castSucc)*f (Fin.last n) := prodLast f
theorem exact_prod_cons (x:M) (f:Fin n→M) : finiteProdCF (vCons x f)=x*finiteProdCF f :=
  (prodSucc (vCons x f)).trans (congr2 (·*·) (vConsZeroPA C x f) (prodCongr _ _ (vConsSuccPA C x f)))
theorem exact_prod_univ_one (f:Fin 1→M) : finiteProdCF f=f (zeroAt 0) := (prodSucc f).trans ((congrArg (f (zeroAt 0)*·) (exact_prod_univ_zero _)).trans (mul_one _))

theorem exact_prod_const (n:Nat) (x:M) : finiteProdCF (fun _:Fin n=>x)=x^n := by
  induction n with
  | zero => exact (exact_prod_univ_zero _).trans (pow_zero x).symm
  | succ n ih => exact (prodLast (fun _:Fin (n+1)=>x)).trans ((congrArg (·*x) ih).trans (pow_succ x n).symm)
theorem prodAllOne (f:Fin n→M) (h:∀ i,f i=1) : finiteProdCF f=1 := by
  induction n with
  | zero => exact exact_prod_univ_zero f
  | succ n ih => exact (prodSucc f).trans ((congr2 (·*·) (h _) (ih _ (fun i=>h i.succ))).trans (mul_one _))

theorem exact_prod_univ_getElem (l:List M) : finiteProdCF l.get=l.foldr (·*·) 1 := (prodViaOfFn _).trans (congrArg (fun l:List M=>l.foldr (·*·) 1) (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l))

theorem exact_prod_univ_two (f:Fin 2→M) : finiteProdCF f=f ((zeroAt 0).castSucc) * f ((zeroAt 0).succ) := (prodLast f).trans (congrArg (·*f (Fin.last 1)) (exact_prod_univ_one (fun i=>f i.castSucc)))
theorem exact_prod_univ_three (f:Fin 3→M) : finiteProdCF f=f ((zeroAt 0).castSucc.castSucc) * f ((zeroAt 0).succ.castSucc) * f ((zeroAt 0).succ.succ) := (prodLast f).trans (congrArg (·*f (Fin.last 2)) (exact_prod_univ_two (fun i=>f i.castSucc)))
theorem exact_prod_univ_four (f:Fin 4→M) : finiteProdCF f=f ((zeroAt 0).castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.castSucc.castSucc) * f ((zeroAt 0).succ.succ.castSucc) * f ((zeroAt 0).succ.succ.succ) := (prodLast f).trans (congrArg (·*f (Fin.last 3)) (exact_prod_univ_three (fun i=>f i.castSucc)))
theorem exact_prod_univ_five (f:Fin 5→M) : finiteProdCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.castSucc) * f ((zeroAt 0).succ.succ.succ.succ) := (prodLast f).trans (congrArg (·*f (Fin.last 4)) (exact_prod_univ_four (fun i=>f i.castSucc)))
theorem exact_prod_univ_six (f:Fin 6→M) : finiteProdCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.succ) := (prodLast f).trans (congrArg (·*f (Fin.last 5)) (exact_prod_univ_five (fun i=>f i.castSucc)))
theorem exact_prod_univ_seven (f:Fin 7→M) : finiteProdCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.castSucc.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.succ.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.succ.succ) := (prodLast f).trans (congrArg (·*f (Fin.last 6)) (exact_prod_univ_six (fun i=>f i.castSucc)))
theorem exact_prod_univ_eight (f:Fin 8→M) : finiteProdCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.castSucc.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.castSucc.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.castSucc.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.succ.castSucc.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.succ.succ.castSucc) * f ((zeroAt 0).succ.succ.succ.succ.succ.succ.succ) := (prodLast f).trans (congrArg (·*f (Fin.last 7)) (exact_prod_univ_seven (fun i=>f i.castSucc)))

end Mul
section Add
variable {M : Type u} [AddCommMonoid M] {n : Nat}
theorem sumViaOfFn (f : Fin n → M) : finiteSumCF f = (List.ofFn f).foldr (·+·) 0 := (finSumNativePA C n f).symm.trans (finSumOfFnPA C n f)
theorem sumCongr (f g : Fin n → M) (h : ∀ i, f i=g i) : finiteSumCF f=finiteSumCF g :=
  (sumViaOfFn f).trans ((congrArg (fun l:List M => l.foldr (·+·) 0) (ofFnPointwisePA (shiftC C) (unshiftC C) (zeroC C) n f g h)).trans (sumViaOfFn g).symm)
theorem sumSucc (f : Fin (n+1) → M) : finiteSumCF f=f (zeroAt n)+finiteSumCF (fun i:Fin n=>f i.succ) := by
  calc
    _=(List.ofFn f).foldr (·+·) 0 := sumViaOfFn f
    _=f (zeroAt n)+(List.ofFn (fun i:Fin n=>f i.succ)).foldr (·+·) 0 := congrArg (fun l:List M=>l.foldr (·+·) 0) (ofFnSuccCF f)
    _=_ := congrArg (f (zeroAt n)+·) (sumViaOfFn (fun i:Fin n=>f i.succ)).symm
theorem sumLast (f : Fin (n+1) → M) : finiteSumCF f=finiteSumCF (fun i:Fin n=>f i.castSucc)+f (Fin.last n) := by
  calc
    _=(List.ofFn f).foldr (·+·) 0 := sumViaOfFn f
    _=((List.ofFn (fun i:Fin n=>f i.castSucc))++[f (Fin.last n)]).foldr (·+·) 0 := congrArg (fun l:List M=>l.foldr (·+·) 0) (ofFnSnocPA C n f)
    _=(List.ofFn (fun i:Fin n=>f i.castSucc)).foldr (·+·) 0+f (Fin.last n) := foldrSnocAddCF _ _
    _=_ := congrArg (·+f (Fin.last n)) (sumViaOfFn (fun i:Fin n=>f i.castSucc)).symm
theorem exact_sum_ofFn (f:Fin n→M) : (List.ofFn f).foldr (·+·) 0=finiteSumCF f := (sumViaOfFn f).symm
theorem exact_sum_univ_def (f:Fin n→M) : finiteSumCF f=((List.finRange n).map f).foldr (·+·) 0 := (sumViaOfFn f).trans (congrArg (fun l:List M=>l.foldr (·+·) 0) (finRangeOfFnMapPA (shiftC C) (unshiftC C) (zeroC C) n f))
theorem exact_sum_univ_zero (f:Fin 0→M) : finiteSumCF f=0 := (sumViaOfFn f)
theorem exact_sum_univ_succ (f:Fin (n+1)→M) : finiteSumCF f=f (zeroAt n)+finiteSumCF (fun i:Fin n=>f i.succ) := sumSucc f
theorem exact_sum_univ_castSucc (f:Fin (n+1)→M) : finiteSumCF f=finiteSumCF (fun i:Fin n=>f i.castSucc)+f (Fin.last n) := sumLast f
theorem exact_sum_cons (x:M) (f:Fin n→M) : finiteSumCF (vCons x f)=x+finiteSumCF f :=
  (sumSucc (vCons x f)).trans (congr2 (·+·) (vConsZeroPA C x f) (sumCongr _ _ (vConsSuccPA C x f)))
theorem exact_sum_univ_one (f:Fin 1→M) : finiteSumCF f=f (zeroAt 0) := (sumSucc f).trans ((congrArg (f (zeroAt 0)+·) (exact_sum_univ_zero _)).trans (add_zero _))

theorem exact_sum_const (n:Nat) (x:M) : finiteSumCF (fun _:Fin n=>x)=n • x := by
  induction n with
  | zero => exact (exact_sum_univ_zero _).trans (zero_nsmul x).symm
  | succ n ih => exact (sumLast (fun _:Fin (n+1)=>x)).trans ((congrArg (·+x) ih).trans (succ_nsmul x n).symm)
theorem sumAllOne (f:Fin n→M) (h:∀ i,f i=0) : finiteSumCF f=0 := by
  induction n with
  | zero => exact exact_sum_univ_zero f
  | succ n ih => exact (sumSucc f).trans ((congr2 (·+·) (h _) (ih _ (fun i=>h i.succ))).trans (add_zero _))

theorem exact_sum_univ_getElem (l:List M) : finiteSumCF l.get=l.foldr (·+·) 0 := (sumViaOfFn _).trans (congrArg (fun l:List M=>l.foldr (·+·) 0) (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l))

theorem exact_sum_univ_two (f:Fin 2→M) : finiteSumCF f=f ((zeroAt 0).castSucc) + f ((zeroAt 0).succ) := (sumLast f).trans (congrArg (·+f (Fin.last 1)) (exact_sum_univ_one (fun i=>f i.castSucc)))
theorem exact_sum_univ_three (f:Fin 3→M) : finiteSumCF f=f ((zeroAt 0).castSucc.castSucc) + f ((zeroAt 0).succ.castSucc) + f ((zeroAt 0).succ.succ) := (sumLast f).trans (congrArg (·+f (Fin.last 2)) (exact_sum_univ_two (fun i=>f i.castSucc)))
theorem exact_sum_univ_four (f:Fin 4→M) : finiteSumCF f=f ((zeroAt 0).castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.castSucc.castSucc) + f ((zeroAt 0).succ.succ.castSucc) + f ((zeroAt 0).succ.succ.succ) := (sumLast f).trans (congrArg (·+f (Fin.last 3)) (exact_sum_univ_three (fun i=>f i.castSucc)))
theorem exact_sum_univ_five (f:Fin 5→M) : finiteSumCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.castSucc) + f ((zeroAt 0).succ.succ.succ.succ) := (sumLast f).trans (congrArg (·+f (Fin.last 4)) (exact_sum_univ_four (fun i=>f i.castSucc)))
theorem exact_sum_univ_six (f:Fin 6→M) : finiteSumCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.succ) := (sumLast f).trans (congrArg (·+f (Fin.last 5)) (exact_sum_univ_five (fun i=>f i.castSucc)))
theorem exact_sum_univ_seven (f:Fin 7→M) : finiteSumCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.castSucc.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.succ.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.succ.succ) := (sumLast f).trans (congrArg (·+f (Fin.last 6)) (exact_sum_univ_six (fun i=>f i.castSucc)))
theorem exact_sum_univ_eight (f:Fin 8→M) : finiteSumCF f=f ((zeroAt 0).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.castSucc.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.castSucc.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.castSucc.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.succ.castSucc.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.succ.succ.castSucc) + f ((zeroAt 0).succ.succ.succ.succ.succ.succ.succ) := (sumLast f).trans (congrArg (·+f (Fin.last 7)) (exact_sum_univ_seven (fun i=>f i.castSucc)))

end Add

theorem exact_prod_univ_fun_getElem {A:Type u} {M:Type v} [CommMonoid M] (l:List A) (f:A→M) : finiteProdCF (fun i:Fin l.length=>f (l.get i))=(l.map f).foldr (·*·) 1 :=
  (prodViaOfFn _).trans (congrArg (fun l:List M=>l.foldr (·*·) 1) ((ofFnMapPA (shiftC C) (unshiftC C) (zeroC C) l.length l.get f).trans (congrArg (fun l:List A=>l.map f) (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l))))
theorem exact_sum_univ_fun_getElem {A:Type u} {M:Type v} [AddCommMonoid M] (l:List A) (f:A→M) : finiteSumCF (fun i:Fin l.length=>f (l.get i))=(l.map f).foldr (·+·) 0 :=
  (sumViaOfFn _).trans (congrArg (fun l:List M=>l.foldr (·+·) 0) ((ofFnMapPA (shiftC C) (unshiftC C) (zeroC C) l.length l.get f).trans (congrArg (fun l:List A=>l.map f) (ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l))))
end Peanlib.FinBigOps
