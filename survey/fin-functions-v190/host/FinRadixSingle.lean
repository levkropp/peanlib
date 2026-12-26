import FinPartialFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinPartialFold
namespace Peanlib.FinRadixSingle
universe u
set_option maxHeartbeats 0

def sumOfFnNat {n:Nat}(f:Fin n→Nat) : Nat := (List.ofFn f).foldr Nat.add 0
def sumFinRangeNat {n:Nat}(f:Fin n→Nat) : Nat := ((List.finRange n).map f).foldr Nat.add 0

theorem sumOfFnZero (n:Nat)(f:Fin n→Nat)(h:∀ i,f i=0) : sumOfFnNat f=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold sumOfFnNat
    rw [ofFnSplitPA n f]
    change f (zeroAt n)+sumOfFnNat (fun i:Fin n=>f i.succ)=0
    rw [h _,ih _ (fun i=>h i.succ)]

theorem sumSingleOfFn (n:Nat)(f:Fin n→Nat)(i:Fin n)(h:∀ j,j≠i→f j=0) : sumOfFnNat f=f i := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    unfold sumOfFnNat
    rw [ofFnSplitPA n f]
    change f (zeroAt n)+sumOfFnNat (fun j:Fin n=>f j.succ)=f i
    cases i with
    | mk k hk=>
      cases k with
      | zero=>
        have hz:∀ j:Fin n, f j.succ=0 := fun j=>h j.succ (fun e=>Nat.noConfusion (congrArg Fin.val e))
        rw [sumOfFnZero n _ hz,Nat.add_zero]
        exact congrArg f (Fin.eq_of_val_eq rfl)
      | succ k=>
        let j:Fin n:=⟨k,Nat.lt_of_succ_lt_succ hk⟩
        have hz:f (zeroAt n)=0:=h _ (fun e=>Nat.noConfusion (congrArg Fin.val e))
        have tailZero:∀ l:Fin n,l≠j→f l.succ=0:=fun l hl=>h _ (fun e=>hl (Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val e))))
        rw [hz,ih (fun l:Fin n=>f l.succ) j tailZero,Nat.zero_add]
        exact congrArg f (Fin.eq_of_val_eq rfl)

theorem sumSingleFinRange {n:Nat}(f:Fin n→Nat)(i:Fin n)(h:∀ j,j≠i→f j=0) : sumFinRangeNat f=f i := by
  exact (congrArg (fun l:List Nat=>l.foldr Nat.add 0) (finRangeOfFnMapPA (shiftC C) (unshiftC C) (zeroC C) n f).symm).trans (sumSingleOfFn n f i h)

def finDecEqCF {n:Nat} (a b:Fin n) : Decidable (a=b) :=
  match Nat.decEq a.val b.val with
  | .isTrue h => .isTrue (Fin.eq_of_val_eq h)
  | .isFalse h => .isFalse (fun e=>h (congrArg Fin.val e))
def digitCF {n:Nat}(sizes:Fin n→Nat)[nz:∀ i,@NeZero Nat ⟨0⟩ (sizes i)](i:Fin n)(j:Fin (sizes i))(x:Fin n) : Fin (sizes x) :=
  @Function.update (Fin n) (fun x=>Fin (sizes x)) (@finDecEqCF n) (fun x=>@Fin.ofNat (sizes x) (nz x) 0) i j x

theorem digitSame {n:Nat}(sizes:Fin n→Nat)[nz:∀ i,@NeZero Nat ⟨0⟩ (sizes i)](i:Fin n)(j:Fin (sizes i)) : (digitCF sizes i j i).val=j.val := by
  unfold digitCF Function.update
  rw [dif_pos rfl]

theorem digitOther {n:Nat}(sizes:Fin n→Nat)[nz:∀ i,@NeZero Nat ⟨0⟩ (sizes i)](i:Fin n)(j:Fin (sizes i))(x:Fin n)(h:x≠i) : (digitCF sizes i j x).val=0 := by
  unfold digitCF Function.update
  rw [dif_neg h]
  exact Nat.zero_mod _

theorem weightedSingle {n:Nat}(sizes:Fin n→Nat)[nz:∀ i,@NeZero Nat ⟨0⟩ (sizes i)](i:Fin n)(j:Fin (sizes i))(w:Fin n→Nat) :
    sumFinRangeNat (fun x=>(digitCF sizes i j x).val*w x)=j.val*w i := by
  calc
    _=(digitCF sizes i j i).val*w i:=sumSingleFinRange _ i (fun x hx=>(congrArg (·*w x) (digitOther sizes i j x hx)).trans (Nat.zero_mul _))
    _=_:=congrArg (·*w i) (digitSame sizes i j)

theorem exact_finFunctionFinEquiv_single {m n:Nat}[nz:@NeZero Nat ⟨0⟩ m](i:Fin n)(j:Fin m) :
    (letI : ∀ i:Fin n,@NeZero Nat ⟨0⟩ ((fun _=>m) i) := fun _=>nz
     sumFinRangeNat (fun x=>(digitCF (fun _=>m) i j x).val*Nat.pow m x.val)=j.val*Nat.pow m i.val) := by
  letI : ∀ i:Fin n,@NeZero Nat ⟨0⟩ ((fun _=>m) i):=fun _=>nz
  exact weightedSingle (fun _=>m) i j (fun x=>Nat.pow m x.val)

def mixedWeight {m:Nat}(n:Fin m→Nat)(i:Fin m) : Nat :=
  ((List.finRange i.val).map (fun j=>n (j.castLE (Nat.le_of_lt i.isLt)))).foldr Nat.mul 1

theorem exact_finPiFinEquiv_single {m:Nat}{n:Fin m→Nat}[nz:∀ i,@NeZero Nat ⟨0⟩ (n i)](i:Fin m)(j:Fin (n i)) :
    sumFinRangeNat (fun x=>(digitCF n i j x).val*mixedWeight n x)=j.val*mixedWeight n i :=
  weightedSingle n i j (mixedWeight n)
end Peanlib.FinRadixSingle
#print axioms Peanlib.FinRadixSingle.exact_finFunctionFinEquiv_single
#print axioms Peanlib.FinRadixSingle.exact_finPiFinEquiv_single

#print axioms Peanlib.FinRadixSingle.digitCF
#print axioms Peanlib.FinRadixSingle.digitSame
#print axioms Peanlib.FinRadixSingle.digitOther
#print axioms Peanlib.FinRadixSingle.weightedSingle
#print axioms Fin.ofNat
