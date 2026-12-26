import FinTupleInsert
import FinTupleCons
import FinCycleRangeInverse
namespace Peanlib.FinPermDecomposeCF
open Peanlib.FinTupleInsert Peanlib.FinTupleCons Peanlib.CycleRangeExact Peanlib.CycleRangeInverse
set_option linter.unusedVariables false
abbrev zeroAtCF (n:Nat) : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
def encodeCF {n:Nat} (p:Fin (n+1)) : Option (Fin n) :=
  insertCF (α:=fun _=>Option (Fin n)) (zeroAtCF n) none some p
def decodeCF {n:Nat} (x:Option (Fin n)) : Fin (n+1) :=
  x.casesOn' (zeroAtCF n) (aboveCF (zeroAtCF n))
def optionSwapCF {n:Nat} (a b r:Option (Fin n)) : Option (Fin n) :=
  if r=a then b else if r=b then a else r
def decompFwdCF {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) (k:Fin (n+1)) : Fin (n+1) :=
  decodeCF (optionSwapCF none (encodeCF p) (Option.map e.toFun (encodeCF k)))
def decompFwdRaw {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) (k:Fin (n+1)) : Fin (n+1) :=
  Equiv.Perm.decomposeFin.symm (p,e) k
theorem encodeZeroCF {n:Nat} : encodeCF (zeroAtCF n)=none := by
  unfold encodeCF insertCF
  rw [dif_pos rfl]
theorem encodeSuccCF {n:Nat} (x:Fin n) : encodeCF x.succ=some x := by
  unfold encodeCF insertCF
  have ne : x.succ≠zeroAtCF n := fun e=>Nat.noConfusion (congrArg Fin.val e)
  have nh : ¬x.succ < zeroAtCF n := fun h=>Nat.not_lt_zero _ h
  rw [dif_neg ne,dif_neg nh]
  have eqi : aboveIndex (zeroAtCF n) x.succ (aboveOfNe (zeroAtCF n) x.succ ne nh)=x := Fin.eq_of_val_eq rfl
  exact transportIndex (α:=fun _=>Option (Fin n)) (zeroAtCF n) some eqi (aboveEq (zeroAtCF n) x.succ (aboveOfNe (zeroAtCF n) x.succ ne nh))
theorem decodeNoneCF {n:Nat} : decodeCF (n:=n) none=zeroAtCF n := rfl
theorem decodeSomeCF {n:Nat} (x:Fin n) : decodeCF (some x)=x.succ := by
  change aboveCF (zeroAtCF n) x=x.succ
  unfold aboveCF
  rw [if_neg (Nat.not_lt_zero _)]
  rfl
theorem decodeEncodeCF {n:Nat} (p:Fin (n+1)) : decodeCF (encodeCF p)=p := by
  obtain ⟨k,hk⟩ := p
  cases k with
  | zero =>
    change decodeCF (encodeCF (zeroAtCF n))=zeroAtCF n
    rw [encodeZeroCF,decodeNoneCF]
  | succ k =>
    let x : Fin n := ⟨k,Nat.lt_of_succ_lt_succ hk⟩
    change decodeCF (encodeCF x.succ)=x.succ
    rw [encodeSuccCF,decodeSomeCF]
end Peanlib.FinPermDecomposeCF
#print axioms Peanlib.FinPermDecomposeCF.encodeCF
#print axioms Peanlib.FinPermDecomposeCF.decodeCF
#print axioms Peanlib.FinPermDecomposeCF.optionSwapCF
#print axioms Peanlib.FinPermDecomposeCF.decompFwdCF
#print axioms Peanlib.FinPermDecomposeCF.encodeZeroCF
#print axioms Peanlib.FinPermDecomposeCF.encodeSuccCF
#print axioms Peanlib.FinPermDecomposeCF.decodeEncodeCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.FinPermDecomposeCF.decompFwdRaw) (mkConst `Peanlib.FinPermDecomposeCF.decompFwdCF) | throwError "actual full Fin permutation decomposition forward mismatch"
  IO.println "kernel native Fin permutation decomposition forward identity"