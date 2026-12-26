import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
import FinPartialFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinPartialFold
namespace Peanlib.FinTakeFold
universe u v w

theorem decideTrueCF (p:Prop)[d:Decidable p](h:p) : decide p=true := by cases d with | isTrue _=>rfl | isFalse hn=>exact False.elim (hn h)
theorem decideFalseCF (p:Prop)[d:Decidable p](h:¬p) : decide p=false := by cases d with | isTrue he=>exact False.elim (h he) | isFalse _=>rfl
def belowBool {n:Nat}(k:Nat)(i:Fin n) : Bool := decide (i.val<k)
theorem belowZero {n:Nat}(i:Fin n) : belowBool 0 i=false := decideFalseCF _ (Nat.not_lt_zero _)
theorem belowSuccHead (n k:Nat) : belowBool (k+1) (zeroAt n)=true := decideTrueCF _ (Nat.zero_lt_succ _)
theorem belowSuccTail {n:Nat}(k:Nat)(i:Fin n) : belowBool (k+1) i.succ=belowBool k i := by
  by_cases h:i.val<k
  · exact (decideTrueCF _ (Nat.succ_lt_succ h)).trans (decideTrueCF _ h).symm
  · exact (decideFalseCF _ (fun he=>h (Nat.lt_of_succ_lt_succ he))).trans (decideFalseCF _ h).symm

theorem filterMapCF {A:Type u}{B:Type v}(l:List A)(g:A→B)(p:B→Bool)(q:A→Bool)(h:∀ x,p (g x)=q x) : (l.map g).filter p=(l.filter q).map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (bif p (g a) then g a::(l.map g).filter p else (l.map g).filter p)=(bif q a then a::l.filter q else l.filter q).map g
    rw [h a]
    cases q a with
    | false=>exact ih
    | true=>exact congrArg (g a::·) ih
theorem filterFalseCF {A:Type u}(l:List A)(q:A→Bool)(h:∀ x,q x=false) : l.filter q=[] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (bif q a then a::l.filter q else l.filter q)=[];rw [h a];exact ih
theorem mapMapCF {A:Type u}{B:Type v}{D:Type w}(l:List A)(g:A→B)(f:B→D) : (l.map g).map f=l.map (fun a=>f (g a)) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (f (g a)::·) ih
theorem mapIDCF {A:Type u}(l:List A) : l.map (fun x=>x)=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih

def indexList (n:Nat) := List.ofFn (fun i:Fin n=>i)
theorem indexRangePA (n:Nat) : indexList n=List.finRange n := (finRangeOfFnMapPA (shiftC C) (unshiftC C) (zeroC C) n (fun i=>i)).trans (mapIDCF _)
theorem filterIndexSucc (n k:Nat) : (indexList (n+1)).filter (belowBool (k+1))=zeroAt n::((indexList n).filter (belowBool k)).map Fin.succ := by
  have e:indexList (n+1)=zeroAt n::(indexList n).map Fin.succ := (ofFnSplitPA n (fun i:Fin (n+1)=>i)).trans (congrArg (zeroAt n::·) (ofFnMapPA (shiftC C) (unshiftC C) (zeroC C) n (fun i:Fin n=>i) Fin.succ))
  rw [e]
  change (bif belowBool (k+1) (zeroAt n) then zeroAt n::((indexList n).map Fin.succ).filter (belowBool (k+1)) else ((indexList n).map Fin.succ).filter (belowBool (k+1)))=_
  rw [belowSuccHead n k]
  exact congrArg (zeroAt n::·) (filterMapCF (indexList n) Fin.succ (belowBool (k+1)) (belowBool k) (belowSuccTail k))
theorem takeFilterPA {A:Type u}(n k:Nat)(f:Fin n→A) : (List.ofFn f).take k=((indexList n).filter (belowBool k)).map f := by
  induction n generalizing k with
  | zero=>cases k <;> rfl
  | succ n ih=>
    cases k with
    | zero=>exact (congrArg (fun l:List (Fin (n+1))=>l.map f) (filterFalseCF (indexList (n+1)) (belowBool 0) belowZero)).symm
    | succ k=>
      calc
        _=f (zeroAt n)::(List.ofFn (fun i:Fin n=>f i.succ)).take k := congrArg (fun l:List A=>l.take (k+1)) (ofFnSplitPA n f)
        _=f (zeroAt n)::((indexList n).filter (belowBool k)).map (fun i=>f i.succ) := congrArg (f (zeroAt n)::·) (ih k _)
        _=f (zeroAt n)::(((indexList n).filter (belowBool k)).map Fin.succ).map f := congrArg (f (zeroAt n)::·) (mapMapCF _ Fin.succ f).symm
        _=_ := (congrArg (fun l:List (Fin (n+1))=>l.map f) (filterIndexSucc n k)).symm

theorem takeFinRangePA {A:Type u}(n k:Nat)(f:Fin n→A) : (List.ofFn f).take k=((List.finRange n).filter (belowBool k)).map f :=
  (takeFilterPA n k f).trans (congrArg (fun l:List (Fin n)=>(l.filter (belowBool k)).map f) (indexRangePA n))
theorem exact_List_prod_take_ofFn {M:Type u}[CommMonoid M]{n:Nat}(f:Fin n→M)(i:Nat) : ((List.ofFn f).take i).foldr (·*·) 1=(((List.finRange n).filter (belowBool i)).map f).foldr (·*·) 1 := congrArg (fun l:List M=>l.foldr (·*·) 1) (takeFinRangePA n i f)
theorem exact_List_sum_take_ofFn {M:Type u}[AddCommMonoid M]{n:Nat}(f:Fin n→M)(i:Nat) : ((List.ofFn f).take i).foldr (·+·) 0=(((List.finRange n).filter (belowBool i)).map f).foldr (·+·) 0 := congrArg (fun l:List M=>l.foldr (·+·) 0) (takeFinRangePA n i f)
end Peanlib.FinTakeFold