import FinTupleIndex
namespace Peanlib.FinTupleInsert
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
theorem snocCastSucc (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (p:∀ i:Fin n,α i.castSucc) (x:α (Fin.last n)) (i:Fin n) :
    Fin.snoc p x i.castSucc=p i := by
  let q : Fin (n+1) := ⟨i.val,(nLtIff _ _).mp (grow cert n 1 i.val ((nLtIff _ _).mpr i.isLt))⟩
  change Fin.snoc p x q=p i
  unfold Fin.snoc
  rw [dif_pos (show q.val<n from i.isLt)]
  rfl
def zeroCF (n:Nat) [NeZero n] : Fin n := ⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩
theorem snocZero (cert:Cert) {n:Nat} [NeZero n] {α:Fin (n+1)→Sort u} (p:∀ i:Fin n,α i.castSucc) (x:α (Fin.last n)) :
    Fin.snoc p x (zeroCF n).castSucc=p (zeroCF n) := snocCastSucc cert p x (zeroCF n)
theorem snocLast (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (p:∀ i:Fin n,α i.castSucc) (x:α (Fin.last n)) :
    Fin.snoc p x (Fin.last n)=x := by
  have h : ¬(Fin.last n).val<n := fun hn=>leNotLt cert n n ((nLeIff _ _).mpr (Nat.le_refl n)) ((nLtIff _ _).mpr hn)
  unfold Fin.snoc
  rw [dif_neg h]
  rfl
theorem snocCastAdd (cert:Cert) {n m:Nat} {α:Fin (n+m+1)→Sort u} (f:∀ i:Fin (n+m),α i.castSucc)
    (a:α (Fin.last (n+m))) (i:Fin n) : Fin.snoc f a (Fin.castAdd (m+1) i)=f (Fin.castAdd m i) := by
  have h : (Fin.castAdd (m+1) i).val<n+m := (nLtIff _ _).mp (grow cert n m i.val ((nLtIff _ _).mpr i.isLt))
  unfold Fin.snoc
  rw [dif_pos h]
  rfl
theorem predBoundNat {n k:Nat} (hp:0<k) (hk:k<n+1) : k-1<n := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ k => exact Nat.lt_of_succ_lt_succ hk
theorem predSplit {k:Nat} (hp:0<k) : (k-1)+1=k := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ k => rfl
def belowIndex {n:Nat} (i j:Fin (n+1)) (h:j<i) : Fin n :=
  ⟨j.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩
def aboveIndex {n:Nat} (i j:Fin (n+1)) (h:i<j) : Fin n :=
  ⟨j.val-1,predBoundNat (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h) j.isLt⟩
theorem belowEq {n:Nat} (i j:Fin (n+1)) (h:j<i) : i.succAbove (belowIndex i j h)=j := by
  unfold Fin.succAbove
  rw [if_pos (show (belowIndex i j h).castSucc<i from h)]
  exact Fin.eq_of_val_eq rfl
theorem aboveEq {n:Nat} (i j:Fin (n+1)) (h:i<j) : i.succAbove (aboveIndex i j h)=j := by
  have split := predSplit (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)
  have hval : i.val<j.val := h
  have hval' : i.val<(j.val-1)+1 := Eq.mpr (congrArg (fun z=>i.val<z) split) hval
  have hi : i.val≤j.val-1 := Nat.le_of_lt_succ hval'
  unfold Fin.succAbove
  rw [if_neg (show ¬(aboveIndex i j h).castSucc<i from Nat.not_lt_of_ge hi)]
  exact Fin.eq_of_val_eq split
theorem aboveOfNe {n:Nat} (i j:Fin (n+1)) (h:j≠i) (hl:¬j<i) : i<j :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_gt hl) (fun e=>h (Fin.eq_of_val_eq e.symm))
def insertCF {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:α i) (p:∀ j:Fin n,α (i.succAbove j)) (j:Fin (n+1)) : α j :=
  if h:j=i then Eq.rec x h.symm
  else if hl:j<i then (belowEq i j hl) ▸ p (belowIndex i j hl)
  else (aboveEq i j (aboveOfNe i j h hl)) ▸ p (aboveIndex i j (aboveOfNe i j h hl))
theorem insertBelow (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (i j:Fin (n+1)) (h:j<i) (x:α i) (p:∀ k:Fin n,α (i.succAbove k)) :
    insertCF i x p j=(belowEq i j h) ▸ p (belowIndex i j h) := by
  have ne : j≠i := fun e=>ltNotEq cert j.val i.val ((nLtIff _ _).mpr h) (congrArg Fin.val e)
  unfold insertCF
  rw [dif_neg ne,dif_pos h]
theorem insertAbove (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (i j:Fin (n+1)) (h:i<j) (x:α i) (p:∀ k:Fin n,α (i.succAbove k)) :
    insertCF i x p j=(aboveEq i j h) ▸ p (aboveIndex i j h) := by
  have ne : j≠i := fun e=>ltNotEq cert i.val j.val ((nLtIff _ _).mpr h) (congrArg Fin.val e.symm)
  have nh : ¬j<i := fun e=>leNotLt cert i.val j.val ((nLeIff _ _).mpr (Nat.le_of_lt h)) ((nLtIff _ _).mpr e)
  unfold insertCF
  rw [dif_neg ne,dif_neg nh]
theorem transportIndex {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (p:∀ j:Fin n,α (i.succAbove j)) {k j:Fin n}
    (e:k=j) (h:i.succAbove k=i.succAbove j) : (h ▸ p k : α (i.succAbove j))=p j := by cases e; rfl
theorem insertSuccAbove (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:α i) (p:∀ j:Fin n,α (i.succAbove j)) (j:Fin n) :
    insertCF i x p (i.succAbove j)=p j := by
  by_cases h:j.val<i.val
  · have hs : i.succAbove j=j.castSucc := if_pos (show j.castSucc<i from h)
    have hb : i.succAbove j<i := hs.symm ▸ h
    rw [insertBelow cert i (i.succAbove j) hb x p]
    have ev : (i.succAbove j).val=j.val := congrArg Fin.val hs
    have ej : belowIndex i (i.succAbove j) hb=j := Fin.eq_of_val_eq ev
    exact transportIndex i p ej (belowEq i (i.succAbove j) hb)
  · have ge := (nLeIff _ _).mp (notLt cert j.val i.val (fun hh=>h ((nLtIff _ _).mp hh)))
    have hs : i.succAbove j=j.succ := if_neg (show ¬j.castSucc<i from h)
    have hb : i<i.succAbove j := hs.symm ▸ Nat.lt_succ_of_le ge
    rw [insertAbove cert i (i.succAbove j) hb x p]
    have ej : aboveIndex i (i.succAbove j) hb=j := Fin.eq_of_val_eq ((congrArg (fun k:Fin (n+1)=>k.val-1) hs).trans rfl)
    exact transportIndex i p ej (aboveEq i (i.succAbove j) hb)
end Peanlib.FinTupleInsert
#print axioms Peanlib.FinTupleInsert.snocCastSucc
#print axioms Peanlib.FinTupleInsert.snocZero
#print axioms Peanlib.FinTupleInsert.snocLast
#print axioms Peanlib.FinTupleInsert.snocCastAdd
#print axioms Peanlib.FinTupleInsert.predBoundNat
#print axioms Peanlib.FinTupleInsert.predSplit
#print axioms Peanlib.FinTupleInsert.belowIndex
#print axioms Peanlib.FinTupleInsert.aboveIndex
#print axioms Peanlib.FinTupleInsert.belowEq
#print axioms Peanlib.FinTupleInsert.aboveEq
#print axioms Peanlib.FinTupleInsert.aboveOfNe
#print axioms Peanlib.FinTupleInsert.insertCF
#print axioms Peanlib.FinTupleInsert.insertBelow
#print axioms Peanlib.FinTupleInsert.insertAbove
#print axioms Peanlib.FinTupleInsert.transportIndex
#print axioms Peanlib.FinTupleInsert.insertSuccAbove
#print axioms Peanlib.FinTupleInsert.zeroCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.insertNth levels) (mkConst `Peanlib.FinTupleInsert.insertCF levels) | throwError "kernel rejected insertNth clone"
  IO.println "kernel Fin.insertNth definitional identity"




