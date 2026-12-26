import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
import FinIntervalFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinIntervalFold
namespace Peanlib.FinIntervalShift
universe u v

theorem rangeShift (a k:Nat) : List.range' (a+1) k=(List.range' a k).map (·+1) := by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>exact congrArg ((a+1)::·) (ih (a+1))
theorem listGetSame {A:Type u}{l r:List A}(e:l=r)(i:Nat)(h:i<l.length)(h':i<r.length) : l.get ⟨i,h⟩=r.get ⟨i,h'⟩ := by cases e;rfl

theorem shiftRangeMap {n m:Nat}{A:Type u}(a k:Nat)(h:∀ x,x∈List.range' (a+1) k→x<n)(h':∀ x,x∈List.range' a k→x<m)(f:Fin n→A)(g:Fin m→A)
  (w:∀ x(hx:x+1<n)(hy:x<m), f ⟨x+1,hx⟩=g ⟨x,hy⟩) : (fromRange (a+1) k h).map f=(fromRange a k h').map g := by
  let l:=List.range' (a+1) k
  let r:=List.range' a k
  let l1:=fromRange (a+1) k h
  let l2:=fromRange a k h'
  have er:l=r.map (·+1):=rangeShift a k
  have el:l.length=r.length:=(congrArg List.length er).trans (basicMapLengthCF (·+1) r)
  have hl1:l1.length=l.length:=basicPmapLengthCF _ _ _
  have hl2:l2.length=r.length:=basicPmapLengthCF _ _ _
  have hm1:(l1.map f).length=l.length:=(basicMapLengthCF f l1).trans hl1
  have hm2:(l2.map g).length=r.length:=(basicMapLengthCF g l2).trans hl2
  apply basicExtGetPA (shiftC Peanlib.FinBigOps.C) (zeroC Peanlib.FinBigOps.C) _ _ (hm1.trans (el.trans hm2.symm))
  intro i hi hj
  have h0:i<l.length:=hm1 ▸ hi
  have hr:i<r.length:=el ▸ h0
  have hm:i<(r.map (·+1)).length:=(congrArg List.length er) ▸ h0
  have h1:i<l1.length:=hl1.symm ▸ h0
  have h2:i<l2.length:=hl2.symm ▸ hr
  have ev:l.get ⟨i,h0⟩=(r.get ⟨i,hr⟩)+1:=(listGetSame er i h0 hm).trans (basicMapReadPA (unshiftC Peanlib.FinBigOps.C) (·+1) r i hr hm).symm
  have e1:l1.get ⟨i,h1⟩=(⟨l.get ⟨i,h0⟩,h _ (basicGetMemPA (unshiftC Peanlib.FinBigOps.C) l ⟨i,h0⟩)⟩:Fin n) := Option.some.inj ((rotGetSome l1 i h1).symm.trans (finRangePmapReadPA (unshiftC Peanlib.FinBigOps.C) (fun x hx=>(⟨x,hx⟩:Fin n)) l h i h0))
  have e2:l2.get ⟨i,h2⟩=(⟨r.get ⟨i,hr⟩,h' _ (basicGetMemPA (unshiftC Peanlib.FinBigOps.C) r ⟨i,hr⟩)⟩:Fin m) := Option.some.inj ((rotGetSome l2 i h2).symm.trans (finRangePmapReadPA (unshiftC Peanlib.FinBigOps.C) (fun x hx=>(⟨x,hx⟩:Fin m)) r h' i hr))
  have en:(r.get ⟨i,hr⟩)+1<n:=ev ▸ (h _ (basicGetMemPA (unshiftC Peanlib.FinBigOps.C) l ⟨i,h0⟩))
  have efin:l1.get ⟨i,h1⟩=(⟨(r.get ⟨i,hr⟩)+1,en⟩:Fin n):=e1.trans (Fin.eq_of_val_eq ev)
  exact (basicMapReadPA (unshiftC Peanlib.FinBigOps.C) f l1 i h1 hi).symm.trans ((congrArg f efin).trans ((w _ _ _).trans ((congrArg g e2.symm).trans (basicMapReadPA (unshiftC Peanlib.FinBigOps.C) g l2 i h2 hj))))
theorem shiftRangeMapEq {n m:Nat}{A:Type u}(a k k':Nat)(he:k=k')(h:∀ x,x∈List.range' (a+1) k→x<n)(h':∀ x,x∈List.range' a k'→x<m)(f:Fin n→A)(g:Fin m→A)
  (w:∀ x(hx:x+1<n)(hy:x<m), f ⟨x+1,hx⟩=g ⟨x,hy⟩) : (fromRange (a+1) k h).map f=(fromRange a k' h').map g := by cases he;exact shiftRangeMap a k h h' f g w
theorem exact_prod_Icc_succ {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalProd (listIcc a.succ b.succ) f=intervalProd (listIcc a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (shiftRangeMapEq _ _ _ (Nat.succ_sub_succ_eq_sub (b.val+1) a.val) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_prod_Ico_succ {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalProd (listIco a.succ b.succ) f=intervalProd (listIco a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (shiftRangeMapEq _ _ _ (Nat.succ_sub_succ_eq_sub b.val a.val) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_prod_Ioc_succ {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalProd (listIoc a.succ b.succ) f=intervalProd (listIoc a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (shiftRangeMapEq _ _ _ (Nat.succ_sub_succ_eq_sub b.val a.val) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_prod_Ioo_succ {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalProd (listIoo a.succ b.succ) f=intervalProd (listIoo a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (shiftRangeMapEq _ _ _ (congrArg (·-1) (Nat.succ_sub_succ_eq_sub b.val a.val)) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_sum_Icc_succ {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalSum (listIcc a.succ b.succ) f=intervalSum (listIcc a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (shiftRangeMapEq _ _ _ (Nat.succ_sub_succ_eq_sub (b.val+1) a.val) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_sum_Ico_succ {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalSum (listIco a.succ b.succ) f=intervalSum (listIco a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (shiftRangeMapEq _ _ _ (Nat.succ_sub_succ_eq_sub b.val a.val) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_sum_Ioc_succ {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalSum (listIoc a.succ b.succ) f=intervalSum (listIoc a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (shiftRangeMapEq _ _ _ (Nat.succ_sub_succ_eq_sub b.val a.val) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_sum_Ioo_succ {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalSum (listIoo a.succ b.succ) f=intervalSum (listIoo a b) (fun i=>f i.succ) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (shiftRangeMapEq _ _ _ (congrArg (·-1) (Nat.succ_sub_succ_eq_sub b.val a.val)) _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))

theorem minBound {n:Nat} (a b:Fin n) : min a.val b.val<n := by rw [Nat.min_def];split;exact a.isLt;exact b.isLt
theorem maxBound {n:Nat} (a b:Fin n) : max a.val b.val<n := by rw [Nat.max_def];split;exact b.isLt;exact a.isLt
def minFinCF {n:Nat} (a b:Fin n) : Fin n := ⟨min a.val b.val,minBound a b⟩
def maxFinCF {n:Nat} (a b:Fin n) : Fin n := ⟨max a.val b.val,maxBound a b⟩
def listUIcc {n:Nat}(a b:Fin n) : List (Fin n) := listIcc (minFinCF a b) (maxFinCF a b)
theorem minShift (a b:Nat):min (a+1) (b+1)=min a b+1 := by
  rw [Nat.min_def,Nat.min_def]
  by_cases h:a≤b
  · rw [if_pos h,if_pos (Nat.succ_le_succ h)]
  · rw [if_neg h,if_neg (fun e=>h (Nat.le_of_succ_le_succ e))]
theorem maxShift (a b:Nat):max (a+1) (b+1)=max a b+1 := by
  rw [Nat.max_def,Nat.max_def]
  by_cases h:a≤b
  · rw [if_pos h,if_pos (Nat.succ_le_succ h)]
  · rw [if_neg h,if_neg (fun e=>h (Nat.le_of_succ_le_succ e))]
theorem shiftRangeMapEq2 {n m:Nat}{A:Type u}(a a' k k':Nat)(ea:a=a'+1)(he:k=k')(h:∀ x,x∈List.range' a k→x<n)(h':∀ x,x∈List.range' a' k'→x<m)(f:Fin n→A)(g:Fin m→A)
  (w:∀ x(hx:x+1<n)(hy:x<m), f ⟨x+1,hx⟩=g ⟨x,hy⟩) : (fromRange a k h).map f=(fromRange a' k' h').map g := by cases ea;exact shiftRangeMapEq _ _ _ he h h' f g w

theorem exact_prod_uIcc_cast {M:Type u} [CommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) : intervalProd (listUIcc (a.cast h) (b.cast h)) f=intervalProd (listUIcc a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_prod_uIcc_castLE {M:Type u} [CommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) : intervalProd (listUIcc (a.castLE h) (b.castLE h)) f=intervalProd (listUIcc a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_prod_uIcc_castAdd {M:Type u} [CommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) : intervalProd (listUIcc (a.castAdd m) (b.castAdd m)) f=intervalProd (listUIcc a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_prod_uIcc_castSucc {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalProd (listUIcc (a.castSucc) (b.castSucc)) f=intervalProd (listUIcc a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_prod_uIcc_succ {M:Type u} [CommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalProd (listUIcc a.succ b.succ) f=intervalProd (listUIcc a b) (fun i=>f i.succ) := by
  have hlen:max (a.val+1) (b.val+1)+1-min (a.val+1) (b.val+1)=max a.val b.val+1-min a.val b.val := by rw [maxShift,minShift];exact Nat.succ_sub_succ_eq_sub _ _
  exact congrArg (fun l:List M=>l.foldr (·*·) 1) (shiftRangeMapEq2 _ _ _ _ (minShift a.val b.val) hlen _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
theorem exact_sum_uIcc_cast {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n=m)(f:Fin m→M)(a b:Fin n) : intervalSum (listUIcc (a.cast h) (b.cast h)) f=intervalSum (listUIcc a b) (fun i=>f (i.cast h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.cast h)) (fun _ _ _=>rfl))
theorem exact_sum_uIcc_castLE {M:Type u} [AddCommMonoid M] {n m:Nat}(h:n≤m)(f:Fin m→M)(a b:Fin n) : intervalSum (listUIcc (a.castLE h) (b.castLE h)) f=intervalSum (listUIcc a b) (fun i=>f (i.castLE h)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castLE h)) (fun _ _ _=>rfl))
theorem exact_sum_uIcc_castAdd {M:Type u} [AddCommMonoid M] {n:Nat}(m:Nat)(f:Fin (n+m)→M)(a b:Fin n) : intervalSum (listUIcc (a.castAdd m) (b.castAdd m)) f=intervalSum (listUIcc a b) (fun i=>f (i.castAdd m)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castAdd m)) (fun _ _ _=>rfl))
theorem exact_sum_uIcc_castSucc {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalSum (listUIcc (a.castSucc) (b.castSucc)) f=intervalSum (listUIcc a b) (fun i=>f (i.castSucc)) := by
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (sameRangeMap _ _ _ _ f (fun i=>f (i.castSucc)) (fun _ _ _=>rfl))
theorem exact_sum_uIcc_succ {M:Type u} [AddCommMonoid M] {n:Nat}(f:Fin (n+1)→M)(a b:Fin n) : intervalSum (listUIcc a.succ b.succ) f=intervalSum (listUIcc a b) (fun i=>f i.succ) := by
  have hlen:max (a.val+1) (b.val+1)+1-min (a.val+1) (b.val+1)=max a.val b.val+1-min a.val b.val := by rw [maxShift,minShift];exact Nat.succ_sub_succ_eq_sub _ _
  exact congrArg (fun l:List M=>l.foldr (·+·) 0) (shiftRangeMapEq2 _ _ _ _ (minShift a.val b.val) hlen _ _ f (fun i=>f i.succ) (fun _ _ _=>rfl))
end Peanlib.FinIntervalShift
