import FinTableBase
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinTupleIndex
open Peanlib.FinTableBase
abbrev SubGraph (a b d:Nat) := NPair (NLe a b→a+d=b) (NLe b a→d=0)
abbrev GrowLaw := ∀ m n i,NLt i m→NLt i (m+n)
abbrev RightLowLaw := ∀ m i,NLe m (m+i)
abbrev RightBoundLaw := ∀ m n i,NLt i n→NLt (m+i) (m+n)
abbrev OffsetLaw := ∀ m i d,SubGraph m (m+i) d→d=i
abbrev NotLtLaw := ∀ a b,¬NLt a b→NLe b a
abbrev LeNotLtLaw := ∀ a b,NLe a b→NLt b a→False
abbrev LtNotEqLaw := ∀ a b,NLt a b→a=b→False
abbrev RevLeftLaw := ∀ m n i x y,(i+1)+x=m+n→(i+1)+y=n→x=m+y
abbrev RevRightLaw := ∀ m n i j x y,n+j=i→(i+1)+x=m+n→(j+1)+y=m→x=y
abbrev SubBoundLaw := ∀ m n i d,m+d=i→NLt i (m+n)→NLt d n
abbrev LastLaw := ∀ n i,NLe n i→NLt i (n+1)→i=n
abbrev Cert := NPair GrowLaw (NPair RightLowLaw (NPair RightBoundLaw (NPair OffsetLaw (NPair NotLtLaw
  (NPair LeNotLtLaw (NPair LtNotEqLaw (NPair RevLeftLaw (NPair RevRightLaw (NPair SubBoundLaw LastLaw)))))))))
theorem grow (cert:Cert) : GrowLaw := fun m n i h no=>cert (fun law _=>law m n i h no)
theorem rightLow (cert:Cert) : RightLowLaw := fun m i no=>cert (fun _ r=>r (fun law _=>law m i no))
theorem rightBound (cert:Cert) : RightBoundLaw := fun m n i h no=>cert (fun _ r=>r (fun _ r=>r (fun law _=>law m n i h no)))
theorem offset (cert:Cert) : OffsetLaw := fun m i d h=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law m i d h)))))
theorem notLt (cert:Cert) : NotLtLaw := fun a b h no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b h no)))))
theorem leNotLt (cert:Cert) : LeNotLtLaw := fun a b h g=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b h g))))))
theorem ltNotEq (cert:Cert) : LtNotEqLaw := fun a b h e=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law a b h e)))))))
theorem revLeft (cert:Cert) : RevLeftLaw := fun m n i x y h k=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law m n i x y h k)))))))))
theorem revRight (cert:Cert) : RevRightLaw := fun m n i j x y h k l=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law m n i j x y h k l))))))))))
theorem subBound (cert:Cert) : SubBoundLaw := fun m n i d h k no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law m n i d h k no))))))))))
theorem lastIndex (cert:Cert) : LastLaw := fun n i h k=>Decidable.byContradiction fun no=>cert (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law n i h k)))))))))))
theorem subZero {x y:Nat} (h:x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))
theorem addSub {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem subCode (a b:Nat) : SubGraph a b (b-a) := fun no=>no (fun h=>addSub ((nLeIff _ _).mp h)) (fun h=>subZero ((nLeIff _ _).mp h))
theorem subBoundCF {m n i:Nat} (hm:m≤i) (hi:i<m+n) : i-m<n := by
  apply Nat.lt_of_not_ge
  intro h
  have e := Nat.add_le_add_left h m
  rw [addSub hm] at e
  exact Nat.not_lt_of_ge e hi
def rightIndex {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin n := ⟨i.val-m,subBoundCF h i.isLt⟩
theorem leftEq {m n:Nat} (i:Fin (m+n)) (h:i.val<m) : Fin.castAdd n (i.castLT h)=i := Fin.eq_of_val_eq rfl
theorem rightEq {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin.natAdd m (rightIndex i h)=i := Fin.eq_of_val_eq (addSub h)
def addCasesCF {m n:Nat} {motive:Fin (m+n)→Sort u}
    (left:∀ i,motive (Fin.castAdd n i)) (right:∀ i,motive (Fin.natAdd m i)) (i:Fin (m+n)) : motive i :=
  if h:i.val<m then (leftEq i h) ▸ left (i.castLT h)
  else (rightEq i (Nat.le_of_not_lt h)) ▸ right (rightIndex i (Nat.le_of_not_lt h))
def appendCF {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin (m+n)) : α :=
  @addCasesCF m n (fun _=>α) f g i
theorem transportConst {α:Sort u} {β:Sort v} {a b:α} (h:a=b) (x:β) : (@Eq.rec α a (fun _ _=>β) x b h)=x := by cases h; rfl
theorem transportDep {α:Sort u} {β:α→Sort v} {a b:α} (h:a=b) (f:∀ a,β a) : (h ▸ f a : β b)=f b := by cases h; rfl
theorem appendLeft (cert:Cert) {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin m) :
    appendCF f g (Fin.castAdd n i)=f i := by
  let q : Fin (m+n) := ⟨i.val,(nLtIff _ _).mp (grow cert m n i.val ((nLtIff _ _).mpr i.isLt))⟩
  have e : q=Fin.castAdd n i := Fin.eq_of_val_eq rfl
  have h : appendCF f g q=f i := by
    unfold appendCF addCasesCF
    rw [dif_pos (show q.val<m from i.isLt)]
    rfl
  exact e ▸ h
theorem appendRight (cert:Cert) {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin n) :
    appendCF f g (Fin.natAdd m i)=g i := by
  let q := Fin.natAdd m i
  have ge : NLe m q.val := rightLow cert m i.val
  have h : ¬q.val<m := fun h=>leNotLt cert m q.val ge ((nLtIff _ _).mpr h)
  have e : rightIndex q (Nat.le_of_not_lt h)=i := Fin.eq_of_val_eq (offset cert m i.val (q.val-m) (subCode m (m+i.val)))
  change appendCF f g q=g i
  unfold appendCF addCasesCF
  rw [dif_neg h]
  exact (transportConst _ _).trans (congrArg g e)
theorem recompose (cert:Cert) {m n:Nat} {α:Fin (m+n)→Sort u} (v:∀ i,α i) (i:Fin (m+n)) :
    addCasesCF (fun j=>v (Fin.castAdd n j)) (fun j=>v (Fin.natAdd m j)) i=v i := by
  by_cases h:i.val<m
  · unfold addCasesCF
    rw [dif_pos h]
    exact transportDep (leftEq i h) v
  · have ge := notLt cert i.val m (fun hh=>h ((nLtIff _ _).mp hh))
    have hf : ¬i.val<m := fun hh=>leNotLt cert m i.val ge ((nLtIff _ _).mpr hh)
    unfold addCasesCF
    rw [dif_neg hf]
    exact transportDep (rightEq i (Nat.le_of_not_lt hf)) v
theorem appendRev (cert:Cert) {m n:Nat} {α:Sort u} (xs:Fin m→α) (ys:Fin n→α) (i:Fin (m+n)) :
    appendCF xs ys i.rev=appendCF (ys∘Fin.rev) (xs∘Fin.rev) (i.cast (Nat.add_comm m n)) := by
  by_cases h:i.val<n
  · let j : Fin n := ⟨i.val,h⟩
    have e : i.cast (Nat.add_comm m n)=Fin.castAdd m j := Fin.eq_of_val_eq rfl
    have hi : (i.val+1)+i.rev.val=m+n := addSub (Nat.succ_le_of_lt i.isLt)
    have hj : (i.val+1)+j.rev.val=n := addSub (Nat.succ_le_of_lt h)
    have er : i.rev=Fin.natAdd m j.rev := Fin.eq_of_val_eq (revLeft cert m n i.val i.rev.val j.rev.val hi hj)
    rw [er,e,appendRight cert,appendLeft cert]
    rfl
  · have gn : NLe n i.val := notLt cert i.val n (fun hh=>h ((nLtIff _ _).mp hh))
    have hn := (nLeIff _ _).mp gn
    have sum : n+(i.val-n)=i.val := addSub hn
    have hi' : i.val<n+m := (Nat.add_comm m n) ▸ i.isLt
    let j : Fin m := ⟨i.val-n,(nLtIff _ _).mp (subBound cert n m i.val (i.val-n) sum ((nLtIff _ _).mpr hi'))⟩
    have e : i.cast (Nat.add_comm m n)=Fin.natAdd n j := Fin.eq_of_val_eq sum.symm
    have hi : (i.val+1)+i.rev.val=m+n := addSub (Nat.succ_le_of_lt i.isLt)
    have hj : (j.val+1)+j.rev.val=m := addSub (Nat.succ_le_of_lt j.isLt)
    have er : i.rev=Fin.castAdd n j.rev := Fin.eq_of_val_eq (revRight cert m n i.val j.val i.rev.val j.rev.val sum hi hj)
    rw [er,e,appendLeft cert,appendRight cert]
    rfl
theorem contractEq (cert:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α→α→α) (g:Fin (n+1)→α) (k:Fin n)
    (h:k.val=j.val) : Fin.contractNth j op g k=op (g k.castSucc) (g k.succ) := by
  have le : NLe j.val k.val := (nLeIff _ _).mpr (Nat.le_of_eq h.symm)
  have nh : ¬k.val<j.val := fun hh=>leNotLt cert j.val k.val le ((nLtIff _ _).mpr hh)
  unfold Fin.contractNth
  rw [if_neg nh,if_pos h]
theorem contractGt (cert:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α→α→α) (g:Fin (n+1)→α) (k:Fin n)
    (h:j.val<k.val) : Fin.contractNth j op g k=g k.succ := by
  have le : NLe j.val k.val := (nLeIff _ _).mpr (Nat.le_of_lt h)
  have nh : ¬k.val<j.val := fun hh=>leNotLt cert j.val k.val le ((nLtIff _ _).mpr hh)
  have ne : k.val≠j.val := fun e=>ltNotEq cert j.val k.val ((nLtIff _ _).mpr h) e.symm
  unfold Fin.contractNth
  rw [if_neg nh,if_neg ne]
theorem contractNe (cert:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α→α→α) (g:Fin (n+1)→α) (k:Fin n)
    (h:j.val≠k.val) : Fin.contractNth j op g k=g (j.succAbove k) := by
  by_cases hl:k.val<j.val
  · unfold Fin.contractNth Fin.succAbove
    rw [if_pos hl,if_pos (show k.castSucc<j from hl)]
  · have le := (nLeIff _ _).mp (notLt cert k.val j.val (fun hh=>hl ((nLtIff _ _).mp hh)))
    have gt := Nat.lt_of_le_of_ne le h
    rw [contractGt cert j op g k gt]
    unfold Fin.succAbove
    rw [if_neg (show ¬k.castSucc<j from hl)]
end Peanlib.FinTupleIndex
#print axioms Peanlib.FinTupleIndex.grow
#print axioms Peanlib.FinTupleIndex.rightLow
#print axioms Peanlib.FinTupleIndex.rightBound
#print axioms Peanlib.FinTupleIndex.offset
#print axioms Peanlib.FinTupleIndex.notLt
#print axioms Peanlib.FinTupleIndex.leNotLt
#print axioms Peanlib.FinTupleIndex.ltNotEq
#print axioms Peanlib.FinTupleIndex.revLeft
#print axioms Peanlib.FinTupleIndex.revRight
#print axioms Peanlib.FinTupleIndex.subBound
#print axioms Peanlib.FinTupleIndex.lastIndex
#print axioms Peanlib.FinTupleIndex.subZero
#print axioms Peanlib.FinTupleIndex.addSub
#print axioms Peanlib.FinTupleIndex.subCode
#print axioms Peanlib.FinTupleIndex.subBoundCF
#print axioms Peanlib.FinTupleIndex.rightIndex
#print axioms Peanlib.FinTupleIndex.leftEq
#print axioms Peanlib.FinTupleIndex.rightEq
#print axioms Peanlib.FinTupleIndex.addCasesCF
#print axioms Peanlib.FinTupleIndex.appendCF
#print axioms Peanlib.FinTupleIndex.transportConst
#print axioms Peanlib.FinTupleIndex.transportDep
#print axioms Peanlib.FinTupleIndex.appendLeft
#print axioms Peanlib.FinTupleIndex.appendRight
#print axioms Peanlib.FinTupleIndex.recompose
#print axioms Peanlib.FinTupleIndex.appendRev
#print axioms Peanlib.FinTupleIndex.contractEq
#print axioms Peanlib.FinTupleIndex.contractGt
#print axioms Peanlib.FinTupleIndex.contractNe

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.addCases levels) (mkConst `Peanlib.FinTupleIndex.addCasesCF levels) | throwError "kernel rejected Fin.addCases clone"
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.append levels) (mkConst `Peanlib.FinTupleIndex.appendCF levels) | throwError "kernel rejected Fin.append clone"
  IO.println "kernel Fin addCases/append definitional identity"
