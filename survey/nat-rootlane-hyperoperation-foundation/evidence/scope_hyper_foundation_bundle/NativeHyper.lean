import Mathlib.Data.Nat.Hyperoperation
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.HyperView
set_option maxRecDepth 16384
def cleanHyper : Nat → Nat → Nat → Nat
  | 0, _, k => k + 1
  | 1, m, 0 => m
  | 2, _, 0 => 0
  | _ + 3, _, 0 => 1
  | n + 1, m, k + 1 => cleanHyper n m (cleanHyper (n + 1) m k)
termination_by n m k => (n,k)
decreasing_by
  · apply Prod.Lex.right
    exact Nat.lt_succ_self _
  · apply Prod.Lex.left
    exact Nat.lt_succ_self _
theorem eqZero (m k:Nat) : cleanHyper 0 m k=k+1 := by
  delta cleanHyper cleanHyper._unary
  rw [WellFounded.fix_eq]
theorem eqOneZero (m:Nat) : cleanHyper 1 m 0=m := by
  delta cleanHyper cleanHyper._unary
  rw [WellFounded.fix_eq]
theorem eqTwoZero (m:Nat) : cleanHyper 2 m 0=0 := by
  delta cleanHyper cleanHyper._unary
  rw [WellFounded.fix_eq]
theorem eqLargeZero (n m:Nat) : cleanHyper (n+3) m 0=1 := by
  delta cleanHyper cleanHyper._unary
  rw [WellFounded.fix_eq]
theorem eqRec (n m k:Nat) : cleanHyper (n+1) m (k+1)=cleanHyper n m (cleanHyper (n+1) m k) := by
  cases n with
  | zero => delta cleanHyper cleanHyper._unary; rw [WellFounded.fix_eq] <;> rfl
  | succ n =>
    cases n with
    | zero => delta cleanHyper cleanHyper._unary; rw [WellFounded.fix_eq] <;> rfl
    | succ n => delta cleanHyper cleanHyper._unary; rw [WellFounded.fix_eq] <;> rfl
end Peanlib.HyperView
#print axioms Peanlib.HyperView.cleanHyper
#print axioms Peanlib.HyperView.cleanHyper.eq_1
#print axioms Peanlib.HyperView.cleanHyper.eq_5
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `hyperoperation) (mkConst `Peanlib.HyperView.cleanHyper) | throwError "actual native hyperoperation clean conversion rejected"
  IO.println "actual whole arbitrary-rank hyperoperation function kernel-defeq"

#print axioms WellFounded.fix_eq
#print axioms Peanlib.HyperView.eqZero
#print axioms Peanlib.HyperView.eqOneZero
#print axioms Peanlib.HyperView.eqTwoZero
#print axioms Peanlib.HyperView.eqLargeZero
#print axioms Peanlib.HyperView.eqRec
