import FinBigOps
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps
namespace Peanlib.FinNatRangeFold
universe u v
set_option maxHeartbeats 0

theorem rangeLoopAppendCF (n:Nat)(l r:List Nat) : List.range.loop n (l++r)=List.range.loop n l++r := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>exact ih (n::l)

theorem rangeSuccCF (n:Nat): List.range (n+1)=List.range n++[n] := rangeLoopAppendCF n [] [n]

theorem mapAppendCF {A:Type u}{B:Type v}(f:A→B)(l r:List A): (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (f a::·) ih

theorem rangeMapOfFn {A:Type u}(n:Nat)(f:Nat→A): (List.range n).map f=List.ofFn (fun i:Fin n=>f i.val) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [rangeSuccCF,mapAppendCF,ih]
    exact (ofFnSnocPA C n (fun i:Fin (n+1)=>f i.val)).symm

theorem exact_prod_range {M:Type u}[CommMonoid M]{n:Nat}(f:Nat→M): ((List.range n).map f).foldr (·*·) 1=finiteProdCF (fun i:Fin n=>f i.val) :=
  (congrArg (fun l:List M=>l.foldr (·*·) 1) (rangeMapOfFn n f)).trans (prodViaOfFn _).symm

theorem exact_sum_range {M:Type u}[AddCommMonoid M]{n:Nat}(f:Nat→M): ((List.range n).map f).foldr (·+·) 0=finiteSumCF (fun i:Fin n=>f i.val) :=
  (congrArg (fun l:List M=>l.foldr (·+·) 0) (rangeMapOfFn n f)).trans (sumViaOfFn _).symm
end Peanlib.FinNatRangeFold
#print axioms Peanlib.FinNatRangeFold.exact_prod_range
#print axioms Peanlib.FinNatRangeFold.exact_sum_range
