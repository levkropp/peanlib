import FinTupleCons
import Mathlib.Data.Fin.VecNotation
namespace Peanlib.MatrixVecExact
open Peanlib.FinTableBase Peanlib.FinTupleCons
set_option linter.unusedVariables false
abbrev ZeroLaw:=∀ n:Nat,NLt 0 (n+1)
abbrev ShiftLaw:=∀ n i:Nat,NLt i n→NLt (i+1) (n+1)
abbrev UnshiftLaw:=∀ n i:Nat,NLt (i+1) (n+1)→NLt i n
abbrev OneLaw:=∀ i:Nat,NLt i 1→i=0
abbrev Cert:=NPair ZeroLaw (NPair ShiftLaw (NPair UnshiftLaw OneLaw))
theorem zeroLaw (c:Cert):ZeroLaw:=fun n no=>c (fun law _=>law n no)
theorem shiftLaw (c:Cert):ShiftLaw:=fun n i h no=>c (fun _ p=>p (fun law _=>law n i h no))
theorem unshiftLaw (c:Cert):UnshiftLaw:=fun n i h no=>c (fun _ p=>p (fun _ q=>q (fun law _=>law n i h no)))
theorem oneLaw (c:Cert) (i:Nat) (h:NLt i 1):i=0:=Decidable.byContradiction (fun no=>c (fun _ p=>p (fun _ q=>q (fun _ law=>no (law i h)))))

def headCF {α:Type u} {n:Nat} (f:Fin (n+1)→α):α:=f (zeroAt n)
def tailCF {α:Type u} {n:Nat} (f:Fin (n+1)→α):Fin n→α:=fun i=>f i.succ

theorem atZero (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin n→α):consCF (α:=fun _=>α) x u (zeroAt n)=x := by
 let i:Fin (n+1):=⟨0,(nLtIff _ _).mp (zeroLaw c n)⟩
 change consCF (α:=fun _=>α) x u i=x
 rfl

theorem atZeroExplicit (c:Cert) {α:Type u} {n:Nat} (h:0<n+1) (x:α) (u:Fin n→α):consCF (α:=fun _=>α) x u ⟨0,h⟩=x := atZero c x u

theorem atSucc (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin n→α) (i:Fin n):consCF (α:=fun _=>α) x u i.succ=u i := by
 let j:Fin (n+1):=⟨i.val+1,(nLtIff _ _).mp (shiftLaw c n i.val ((nLtIff _ _).mpr i.isLt))⟩
 change consCF (α:=fun _=>α) x u j=u i
 rfl

theorem atSuccExplicit (c:Cert) {α:Type u} {n i:Nat} (h:i+1<n+1) (x:α) (u:Fin n→α):consCF (α:=fun _=>α) x u ⟨i+1,h⟩=u ⟨i,Nat.lt_of_succ_lt_succ h⟩ := by
 let j:Fin n:=⟨i,(nLtIff _ _).mp (unshiftLaw c n i ((nLtIff _ _).mpr h))⟩
 exact atSucc c x u j

theorem atOne (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin (n+1)→α):consCF (α:=fun _=>α) x u (zeroAt n).succ=u (zeroAt n) := atSucc c x u (zeroAt n)
theorem atTwo (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin (n+2)→α):consCF (α:=fun _=>α) x u (zeroAt n).succ.succ=headCF (tailCF u) := atSucc c x u (zeroAt n).succ
theorem atThree (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin (n+3)→α):consCF (α:=fun _=>α) x u (zeroAt n).succ.succ.succ=headCF (tailCF (tailCF u)) := atSucc c x u (zeroAt n).succ.succ
theorem atFour (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin (n+4)→α):consCF (α:=fun _=>α) x u (zeroAt n).succ.succ.succ.succ=headCF (tailCF (tailCF (tailCF u))) := atSucc c x u (zeroAt n).succ.succ.succ

theorem headCons (c:Cert) {α:Type u} {n:Nat} (x:α) (u:Fin n→α):headCF (consCF (α:=fun _=>α) x u)=x := atZero c x u

theorem atFinOne (c:Cert) {α:Type u} (x:α) (u:Fin 0→α) (i:Fin 1):consCF (α:=fun _=>α) x u i=x :=
 (Fin.eq_of_val_eq (oneLaw c i.val ((nLtIff _ _).mpr i.isLt)):i=zeroAt 0) ▸ atZero c x u

theorem consInj (c:Cert) {α:Type u} {n:Nat} (x y:α) (u v:Fin n→α):consCF (α:=fun _=>α) x u=consCF (α:=fun _=>α) y v ↔ x=y∧u=v := by
 constructor
 · intro e
   have h:=congrArg (fun f:Fin (n+1)→α=>f (zeroAt n)) e
   exact ⟨(atZero c x u).symm.trans (h.trans (atZero c y v)),congrArg (fun f:Fin (n+1)→α=>fun i:Fin n=>f i.succ) e⟩
 · rintro ⟨rfl,rfl⟩;rfl
end Peanlib.MatrixVecExact
#print axioms Peanlib.MatrixVecExact.zeroLaw
#print axioms Peanlib.MatrixVecExact.shiftLaw
#print axioms Peanlib.MatrixVecExact.unshiftLaw
#print axioms Peanlib.MatrixVecExact.oneLaw
#print axioms Peanlib.MatrixVecExact.headCF
#print axioms Peanlib.MatrixVecExact.tailCF
#print axioms Peanlib.MatrixVecExact.atZero
#print axioms Peanlib.MatrixVecExact.atZeroExplicit
#print axioms Peanlib.MatrixVecExact.atSucc
#print axioms Peanlib.MatrixVecExact.atSuccExplicit
#print axioms Peanlib.MatrixVecExact.atOne
#print axioms Peanlib.MatrixVecExact.atTwo
#print axioms Peanlib.MatrixVecExact.atThree
#print axioms Peanlib.MatrixVecExact.atFour
#print axioms Peanlib.MatrixVecExact.headCons
#print axioms Peanlib.MatrixVecExact.atFinOne
#print axioms Peanlib.MatrixVecExact.consInj