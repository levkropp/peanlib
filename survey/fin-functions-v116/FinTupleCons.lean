import FinTupleIndex
namespace Peanlib.FinTupleCons
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := (hi:i<n+1)→C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i<n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i<n+1)→NatBelow C i→C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (hi:i<n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def consCF {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i
theorem consSucc (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin n) :
    consCF x p i.succ=p i := by
  have hb := (nLtIff _ _).mp (rightBound cert 1 n i.val ((nLtIff _ _).mpr i.isLt))
  have hb' : i.val+1<n+1 := Eq.mp (congrArg (fun z=>z<n+1) (Nat.add_comm 1 i.val)) ((Nat.add_comm 1 n) ▸ hb)
  let q : Fin (n+1) := ⟨i.val+1,hb'⟩
  change consCF x p q=p i
  rfl
theorem consZero (cert:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) : consCF x p (zeroAt n)=x := by
  have hb := (nLtIff _ _).mp (grow cert 1 n 0 ((nLtIff _ _).mpr (Nat.succ_pos 0)))
  let q : Fin (n+1) := ⟨0,(Nat.add_comm 1 n) ▸ hb⟩
  change consCF x p q=x
  rfl
theorem consOne (cert:Cert) {n:Nat} {α:Fin (n+2)→Sort u} (x:α (zeroAt (n+1))) (p:∀ i:Fin (n+1),α i.succ) :
    consCF x p (zeroAt n).succ=p (zeroAt n) := consSucc cert x p (zeroAt n)
theorem consLast (cert:Cert) {n:Nat} {α:Fin (n+2)→Sort u} (x:α (zeroAt (n+1))) (p:∀ i:Fin (n+1),α i.succ) :
    consCF x p (Fin.last (n+1))=p (Fin.last n) := consSucc cert x p (Fin.last n)
end Peanlib.FinTupleCons
#print axioms Peanlib.FinTupleCons.zeroAt
#print axioms Peanlib.FinTupleCons.goBody
#print axioms Peanlib.FinTupleCons.goCF
#print axioms Peanlib.FinTupleCons.inductionCF
#print axioms Peanlib.FinTupleCons.consCF
#print axioms Peanlib.FinTupleCons.consSucc
#print axioms Peanlib.FinTupleCons.consZero
#print axioms Peanlib.FinTupleCons.consOne
#print axioms Peanlib.FinTupleCons.consLast
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.cons levels) (mkConst `Peanlib.FinTupleCons.consCF levels) | throwError "kernel rejected Fin.cons clone"
  IO.println "kernel Fin.cons definitional identity"


