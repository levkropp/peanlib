import FinIntervalFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinIntervalFold
namespace Peanlib.FinIoiFold
universe u
set_option maxHeartbeats 0
theorem rangeLen (a k:Nat) : (List.range' a k).length=k := by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>exact congrArg Nat.succ (ih (a+1))
theorem rangeRead (a k i:Nat) (h:i<(List.range' a k).length) : (List.range' a k).get ⟨i,h⟩=a+i := by
  induction k generalizing a i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      exact (ih (a+1) i (Nat.lt_of_succ_lt_succ h)).trans ((Nat.succ_add a i).trans (Nat.add_succ a i).symm)
theorem ioMap {A:Type u}{n:Nat}(f:Fin (n+1)→A) :
    (listIoc (zeroAt n) (Fin.last n)).map f=List.ofFn (fun i:Fin n=>f i.succ) := by
  let l:=List.range' 1 n
  let h : ∀ x,x∈l→x<n+1:=boundsIoc (zeroAt n) (Fin.last n)
  let k:=fromRange 1 n h
  change k.map f= _
  have hk:k.length=l.length:=basicPmapLengthCF _ _ _
  have hl:l.length=n:=rangeLen 1 n
  have hm:(k.map f).length=n:=(basicMapLengthCF f k).trans (hk.trans hl)
  apply basicExtGetPA (shiftC C) (zeroC C) _ _ (hm.trans (ofFnLenCF n _).symm)
  intro i hi hj
  have hn:i<n:=hm ▸ hi
  have h0:i<l.length:=hl.symm ▸ hn
  have h1:i<k.length:=hk.symm ▸ h0
  have ev:k.get ⟨i,h1⟩=(⟨l.get ⟨i,h0⟩,h _ (basicGetMemPA (unshiftC C) l ⟨i,h0⟩)⟩:Fin (n+1)):=Option.some.inj ((rotGetSome k i h1).symm.trans (finRangePmapReadPA (unshiftC C) (fun x hx=>(⟨x,hx⟩:Fin (n+1))) l h i h0))
  have ef:k.get ⟨i,h1⟩=(⟨i,hn⟩:Fin n).succ:=ev.trans (Fin.eq_of_val_eq ((rangeRead 1 n i h0).trans (Nat.one_add i)))
  exact (basicMapReadPA (unshiftC C) f k i h1 hi).symm.trans ((congrArg f ef).trans (ofFnGetPA (unshiftC C) n (fun i=>f i.succ) i hj hn).symm)
theorem exact_prod_Ioi_zero {M:Type u}[CommMonoid M]{n:Nat}(f:Fin (n+1)→M) : intervalProd (listIoc (zeroAt n) (Fin.last n)) f=finiteProdCF (fun i:Fin n=>f i.succ) :=
  (congrArg (fun l:List M=>l.foldr (·*·) 1) (ioMap f)).trans (prodViaOfFn _).symm
theorem exact_sum_Ioi_zero {M:Type u}[AddCommMonoid M]{n:Nat}(f:Fin (n+1)→M) : intervalSum (listIoc (zeroAt n) (Fin.last n)) f=finiteSumCF (fun i:Fin n=>f i.succ) :=
  (congrArg (fun l:List M=>l.foldr (·+·) 0) (ioMap f)).trans (sumViaOfFn _).symm
end Peanlib.FinIoiFold
#print axioms Peanlib.FinIoiFold.exact_prod_Ioi_zero
#print axioms Peanlib.FinIoiFold.exact_sum_Ioi_zero

