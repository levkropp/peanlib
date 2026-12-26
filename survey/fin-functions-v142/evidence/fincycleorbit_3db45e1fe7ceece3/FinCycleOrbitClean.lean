import FinCycleIntervalClean
namespace Peanlib.CycleOrbitCF
open Peanlib.CycleRangeCF Peanlib.CycleIntervalCF
universe u
set_option linter.unusedVariables false
set_option genInjectivity false
set_option backward.match.sparseCases false
abbrev iterCF {α:Type u} (f:α→α) (n:Nat) (x:α) := (Nat.iterate f n) x
theorem iterStepCF {α:Type u} (f:α→α) (n:Nat) (x:α) : iterCF f n.succ x=f (iterCF f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)
private theorem iterLeftInvCF {α:Type u} (f:Equiv.Perm α) (n:Nat) (x:α) :
    iterCF f.invFun n (iterCF f.toFun n x)=x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change iterCF f.invFun n (f.invFun (iterCF f.toFun n.succ x))=x
    rw [iterStepCF f.toFun n x,f.left_inv]
    exact ih x
private theorem iterRightInvCF {α:Type u} (f:Equiv.Perm α) (n:Nat) (x:α) :
    iterCF f.toFun n (iterCF f.invFun n x)=x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change iterCF f.toFun n (f.toFun (iterCF f.invFun n.succ x))=x
    rw [iterStepCF f.invFun n x,f.right_inv]
    exact ih x
def powNatCF {α:Type u} (f:Equiv.Perm α) (n:Nat) : Equiv.Perm α :=
  ⟨Nat.iterate f.toFun n,Nat.iterate f.invFun n,iterLeftInvCF f n,iterRightInvCF f n⟩
def symmCF {α:Type u} (f:Equiv.Perm α) : Equiv.Perm α :=
  ⟨f.invFun,f.toFun,f.right_inv,f.left_inv⟩
def powIntCF {α:Type u} (f:Equiv.Perm α) (n:Int) : Equiv.Perm α :=
  match n with
  | Int.ofNat k => powNatCF f k
  | Int.negSucc k => symmCF (powNatCF f (k+1))
def powIntRaw {α:Type u} (f:Equiv.Perm α) (n:Int) : Equiv.Perm α := f^n
def cyclePermCF {n:Nat} (i:Fin n) : Equiv.Perm (Fin n) :=
  ⟨cycleFwdCF i,cycleBackCF i,cycleBackFwdCF i,cycleFwdBackCF i⟩
def cyclePermRaw {n:Nat} (i:Fin n) : Equiv.Perm (Fin n) := Fin.cycleRange i
def sameCycleCF {α:Type u} (f:Equiv.Perm α) (x y:α) : Prop := ∃ k:Int,(powIntCF f k).toFun x=y
def isCycleCF {α:Type u} (f:Equiv.Perm α) : Prop := ∃ x, f.toFun x≠x ∧ ∀ {y}, f.toFun y≠y→sameCycleCF f x y
def isCycleRaw {α:Type u} (f:Equiv.Perm α) : Prop := Equiv.Perm.IsCycle f
end Peanlib.CycleOrbitCF
#print axioms Peanlib.CycleOrbitCF.iterStepCF
#print axioms Peanlib.CycleOrbitCF.powNatCF
#print axioms Peanlib.CycleOrbitCF.powIntCF
#print axioms Peanlib.CycleOrbitCF.cyclePermCF
#print axioms Peanlib.CycleOrbitCF.isCycleCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let u := Level.param `u
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleOrbitCF.powIntRaw [u]) (mkConst `Peanlib.CycleOrbitCF.powIntCF [u]) | throwError "native signed permutation power mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleOrbitCF.cyclePermRaw) (mkConst `Peanlib.CycleOrbitCF.cyclePermCF) | throwError "native whole range permutation mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.CycleOrbitCF.isCycleRaw [u]) (mkConst `Peanlib.CycleOrbitCF.isCycleCF [u]) | throwError "native IsCycle predicate mismatch"
  IO.println "kernel native signed finite permutation power and IsCycle identities"