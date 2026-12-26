import FinCycleOrbitExact
namespace Peanlib.FinRotateOrbitExact
open Peanlib.CycleRangeCF Peanlib.CycleRangeExact Peanlib.CycleIntervalCF Peanlib.CycleOrbitCF Peanlib.CycleOrbitExact
set_option linter.unusedVariables false
theorem rotateFwdLastCF {n:Nat} (j:Fin (n+1)) : rotateFwdCF j=cycleFwdCF (Fin.last n) j := by
  have h : rangeCF (Fin.last n) j := (rangeIffCF (Fin.last n) j).mpr j.isLt
  have e : inverseCF (Fin.last n) j h=j := Fin.eq_of_val_eq (inverseValueCF (Fin.last n) j h)
  rw [cycleFwdInsideCF (Fin.last n) j h,e]
  exact Fin.eq_of_val_eq rfl
theorem rotateBackLastCF {n:Nat} (j:Fin (n+1)) : rotateBackCF j=cycleBackCF (Fin.last n) j := by
  have h : rangeCF (Fin.last n) j := (rangeIffCF (Fin.last n) j).mpr j.isLt
  have e : inverseCF (Fin.last n) j h=j := Fin.eq_of_val_eq (inverseValueCF (Fin.last n) j h)
  rw [cycleBackInsideCF (Fin.last n) j h,e]
  exact Fin.eq_of_val_eq rfl
private theorem rotateBackFwdCF {n:Nat} (j:Fin (n+1)) : rotateBackCF (rotateFwdCF j)=j := by
  rw [rotateBackLastCF,rotateFwdLastCF,cycleBackFwdCF]
private theorem rotateFwdBackCF {n:Nat} (j:Fin (n+1)) : rotateFwdCF (rotateBackCF j)=j := by
  rw [rotateFwdLastCF,rotateBackLastCF,cycleFwdBackCF]
def rotatePermCF : (n:Nat)→Equiv.Perm (Fin n)
  | 0 => ⟨id,id,fun _=>rfl,fun _=>rfl⟩
  | n+1 => ⟨rotateFwdCF,rotateBackCF,rotateBackFwdCF,rotateFwdBackCF⟩
private theorem stepRotate (c:Cert4) {n:Nat} (j:Fin (n+1)) (h:j.val < n) : (rotateFwdCF j).val=j.val+1 := by
  rw [rotateFwdLastCF]
  exact coeLt (Peanlib.CycleIntervalExact.base (cycleCert c)) (j:=Fin.last n) h
theorem rotateCycle (c:Cert4) (n:Nat) : isCycleCF (rotatePermCF (n+2)) := by
  let x : Fin (n+2) := ⟨0,Nat.zero_lt_succ _⟩
  refine ⟨x,?_,?_⟩
  · intro e
    have q := stepRotate c x (Nat.zero_lt_succ n)
    exact Nat.succ_ne_self _ (q.symm.trans (congrArg Fin.val e))
  · intro y _
    have hy : x.val+y.val ≤ n+1 := by
      change 0+y.val ≤ n+1
      rw [Nat.zero_add]
      exact Nat.le_of_lt_succ y.isLt
    have h := iterEndpoint c rotateFwdCF x (n+1) y.val hy (fun z _ hz=>stepRotate c z hz)
    refine ⟨Int.ofNat y.val,Fin.eq_of_val_eq ?_⟩
    change (iterCF rotateFwdCF y.val x).val=y.val
    exact h.trans (Nat.zero_add _)
theorem rotateCycleLe (c:Cert4) {n:Nat} (h:2≤n) : isCycleCF (rotatePermCF n) := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  have q : k+2=n := (Nat.add_comm k 2).trans e
  exact q ▸ rotateCycle c k
end Peanlib.FinRotateOrbitExact
#print axioms Peanlib.FinRotateOrbitExact.rotatePermCF
#print axioms Peanlib.FinRotateOrbitExact.rotateCycle
#print axioms Peanlib.FinRotateOrbitExact.rotateCycleLe
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `finRotate) (mkConst `Peanlib.FinRotateOrbitExact.rotatePermCF) | throwError "full raw finRotate permutation mismatch"
  IO.println "kernel native full finRotate identity"