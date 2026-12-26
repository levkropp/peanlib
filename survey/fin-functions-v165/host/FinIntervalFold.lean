import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps
namespace Peanlib.FinIntervalFold
universe u v

theorem rangeUpper (a k x:Nat) (h:x∈List.range' a k) : x<a+k := by
  induction k generalizing a with
  | zero => exact False.elim (nomatch h)
  | succ k ih =>
    change x∈a::List.range' (a+1) k at h
    cases h with
    | head => exact Nat.lt_succ_of_le (Nat.le_add_right _ k)
    | tail _ h =>
      exact ((Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.one_add k))) ▸ (ih (a+1) h)
theorem subZeroCF {a b:Nat}(h:a≤b):a-b=0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => exact (Nat.succ_sub_succ_eq_sub a b).trans (ih (Nat.le_of_succ_le_succ h))
theorem subAddCancelCF {a b:Nat}(h:b≤a):a-b+b=a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a => exact congrArg Nat.succ ((congrArg (·+b) (Nat.succ_sub_succ_eq_sub a b)).trans (ih (Nat.le_of_succ_le_succ h)))
theorem subOneAssocCF (b a:Nat) : b-a-1=b-(a+1) := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => exact (congrArg (·-1) (Nat.zero_sub (a+1))).trans (Nat.zero_sub (a+2)).symm
    | succ b => exact (congrArg (·-1) (Nat.succ_sub_succ_eq_sub b a)).trans ((ih b).trans (Nat.succ_sub_succ_eq_sub b (a+1)).symm)
theorem rangeUpperCut (a stop x:Nat) (h:x∈List.range' a (stop-a)) : x<stop := by
  by_cases hi:a≤stop
  · have e:a+(stop-a)=stop := (Nat.add_comm _ _).trans (subAddCancelCF hi)
    exact e ▸ rangeUpper a (stop-a) x h
  · have e:stop-a=0 := subZeroCF (Nat.le_of_not_ge hi)
    rw [e] at h
    exact False.elim (nomatch h)
def fromRange {n:Nat}(lo k:Nat)(H:∀ x,x∈List.range' lo k→x<n) : List (Fin n) :=
  (List.range' lo k).pmap (fun x h=>⟨x,h⟩) H

def boundsIcc {n:Nat} (a b:Fin n) (x:Nat) (h:x∈List.range' a.val (b.val+1-a.val)) : x<n :=
  Nat.lt_of_lt_of_le (rangeUpperCut a.val (b.val+1) x h) b.isLt
def boundsIco {n:Nat} (a b:Fin n) (x:Nat) (h:x∈List.range' a.val (b.val-a.val)) : x<n :=
  Nat.lt_trans (rangeUpperCut a.val b.val x h) b.isLt
def boundsIoc {n:Nat} (a b:Fin n) (x:Nat) (h:x∈List.range' (a.val+1) (b.val-a.val)) : x<n :=
  Nat.lt_of_lt_of_le (rangeUpperCut (a.val+1) (b.val+1) x ((Nat.succ_sub_succ_eq_sub b.val a.val).symm ▸ h)) b.isLt
def boundsIoo {n:Nat} (a b:Fin n) (x:Nat) (h:x∈List.range' (a.val+1) (b.val-a.val-1)) : x<n :=
  Nat.lt_trans (rangeUpperCut (a.val+1) b.val x ((subOneAssocCF b.val a.val) ▸ h)) b.isLt

def listIcc {n:Nat} (a b:Fin n) : List (Fin n) := fromRange a.val (b.val+1-a.val) (boundsIcc a b)
def listIco {n:Nat} (a b:Fin n) : List (Fin n) := fromRange a.val (b.val-a.val) (boundsIco a b)
def listIoc {n:Nat} (a b:Fin n) : List (Fin n) := fromRange (a.val+1) (b.val-a.val) (boundsIoc a b)
def listIoo {n:Nat} (a b:Fin n) : List (Fin n) := fromRange (a.val+1) (b.val-a.val-1) (boundsIoo a b)

theorem sameRangeMap {n m:Nat}{A:Type u}(lo k:Nat)(h:∀ x,x∈List.range' lo k→x<n)(h':∀ x,x∈List.range' lo k→x<m)(f:Fin n→A)(g:Fin m→A)
  (w:∀ x (hx:x<n)(hy:x<m), f ⟨x,hx⟩=g ⟨x,hy⟩) : (fromRange lo k h).map f=(fromRange lo k h').map g := by
  let l:=List.range' lo k
  let l1:=fromRange lo k h
  let l2:=fromRange lo k h'
  have hl1:l1.length=l.length:=basicPmapLengthCF _ _ _
  have hl2:l2.length=l.length:=basicPmapLengthCF _ _ _
  have hm1:(l1.map f).length=l.length:=(basicMapLengthCF f l1).trans hl1
  have hm2:(l2.map g).length=l.length:=(basicMapLengthCF g l2).trans hl2
  apply basicExtGetPA (shiftC Peanlib.FinBigOps.C) (zeroC Peanlib.FinBigOps.C) _ _ (hm1.trans hm2.symm)
  intro i hi hj
  have h0:i<l.length:=hm1 ▸ hi
  have h1:i<l1.length:=hl1.symm ▸ h0
  have h2:i<l2.length:=hl2.symm ▸ h0
  have e1:l1.get ⟨i,h1⟩=(⟨l.get ⟨i,h0⟩,h _ (basicGetMemPA (unshiftC Peanlib.FinBigOps.C) l ⟨i,h0⟩)⟩:Fin n) := Option.some.inj ((rotGetSome l1 i h1).symm.trans (finRangePmapReadPA (unshiftC Peanlib.FinBigOps.C) (fun x hx=>(⟨x,hx⟩:Fin n)) l h i h0))
  have e2:l2.get ⟨i,h2⟩=(⟨l.get ⟨i,h0⟩,h' _ (basicGetMemPA (unshiftC Peanlib.FinBigOps.C) l ⟨i,h0⟩)⟩:Fin m) := Option.some.inj ((rotGetSome l2 i h2).symm.trans (finRangePmapReadPA (unshiftC Peanlib.FinBigOps.C) (fun x hx=>(⟨x,hx⟩:Fin m)) l h' i h0))
  exact (basicMapReadPA (unshiftC Peanlib.FinBigOps.C) f l1 i h1 hi).symm.trans ((congrArg f e1).trans ((w _ _ _).trans ((congrArg g e2.symm).trans (basicMapReadPA (unshiftC Peanlib.FinBigOps.C) g l2 i h2 hj))))
def intervalProd {n:Nat}{M:Type u}[CommMonoid M] (l:List (Fin n))(f:Fin n→M) : M := (l.map f).foldr (·*·) 1
def intervalSum {n:Nat}{M:Type u}[AddCommMonoid M] (l:List (Fin n))(f:Fin n→M) : M := (l.map f).foldr (·+·) 0
theorem exact_prod_Icc_cast {M:Type u} [CommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIcc (a.cast h) (b.cast h)) f=intervalProd (listIcc a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_prod_Ico_cast {M:Type u} [CommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIco (a.cast h) (b.cast h)) f=intervalProd (listIco a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_prod_Ioc_cast {M:Type u} [CommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIoc (a.cast h) (b.cast h)) f=intervalProd (listIoc a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_prod_Ioo_cast {M:Type u} [CommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIoo (a.cast h) (b.cast h)) f=intervalProd (listIoo a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_prod_Icc_castLE {M:Type u} [CommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIcc (a.castLE h) (b.castLE h)) f=intervalProd (listIcc a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_prod_Ico_castLE {M:Type u} [CommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIco (a.castLE h) (b.castLE h)) f=intervalProd (listIco a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_prod_Ioc_castLE {M:Type u} [CommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIoc (a.castLE h) (b.castLE h)) f=intervalProd (listIoc a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_prod_Ioo_castLE {M:Type u} [CommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalProd (listIoo (a.castLE h) (b.castLE h)) f=intervalProd (listIoo a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_prod_Icc_castAdd {M:Type u} [CommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalProd (listIcc (a.castAdd m) (b.castAdd m)) f=intervalProd (listIcc a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_prod_Ico_castAdd {M:Type u} [CommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalProd (listIco (a.castAdd m) (b.castAdd m)) f=intervalProd (listIco a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_prod_Ioc_castAdd {M:Type u} [CommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalProd (listIoc (a.castAdd m) (b.castAdd m)) f=intervalProd (listIoc a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_prod_Ioo_castAdd {M:Type u} [CommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalProd (listIoo (a.castAdd m) (b.castAdd m)) f=intervalProd (listIoo a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_prod_Icc_castSucc {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalProd (listIcc (a.castSucc) (b.castSucc)) f=intervalProd (listIcc a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_prod_Ico_castSucc {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalProd (listIco (a.castSucc) (b.castSucc)) f=intervalProd (listIco a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_prod_Ioc_castSucc {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalProd (listIoc (a.castSucc) (b.castSucc)) f=intervalProd (listIoc a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_prod_Ioo_castSucc {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalProd (listIoo (a.castSucc) (b.castSucc)) f=intervalProd (listIoo a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_sum_Icc_cast {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIcc (a.cast h) (b.cast h)) f=intervalSum (listIcc a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_sum_Ico_cast {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIco (a.cast h) (b.cast h)) f=intervalSum (listIco a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_sum_Ioc_cast {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIoc (a.cast h) (b.cast h)) f=intervalSum (listIoc a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_sum_Ioo_cast {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIoo (a.cast h) (b.cast h)) f=intervalSum (listIoo a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_sum_Icc_castLE {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIcc (a.castLE h) (b.castLE h)) f=intervalSum (listIcc a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_sum_Ico_castLE {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIco (a.castLE h) (b.castLE h)) f=intervalSum (listIco a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_sum_Ioc_castLE {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIoc (a.castLE h) (b.castLE h)) f=intervalSum (listIoc a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_sum_Ioo_castLE {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) :
    intervalSum (listIoo (a.castLE h) (b.castLE h)) f=intervalSum (listIoo a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_sum_Icc_castAdd {M:Type u} [AddCommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalSum (listIcc (a.castAdd m) (b.castAdd m)) f=intervalSum (listIcc a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_sum_Ico_castAdd {M:Type u} [AddCommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalSum (listIco (a.castAdd m) (b.castAdd m)) f=intervalSum (listIco a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_sum_Ioc_castAdd {M:Type u} [AddCommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalSum (listIoc (a.castAdd m) (b.castAdd m)) f=intervalSum (listIoc a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_sum_Ioo_castAdd {M:Type u} [AddCommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) :
    intervalSum (listIoo (a.castAdd m) (b.castAdd m)) f=intervalSum (listIoo a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_sum_Icc_castSucc {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalSum (listIcc (a.castSucc) (b.castSucc)) f=intervalSum (listIcc a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_sum_Ico_castSucc {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalSum (listIco (a.castSucc) (b.castSucc)) f=intervalSum (listIco a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_sum_Ioc_castSucc {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalSum (listIoc (a.castSucc) (b.castSucc)) f=intervalSum (listIoc a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_sum_Ioo_castSucc {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) :
    intervalSum (listIoo (a.castSucc) (b.castSucc)) f=intervalSum (listIoo a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
end Peanlib.FinIntervalFold
