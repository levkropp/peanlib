import Mathlib.Data.Int.Fib.Basic
import ENatPowGraphRealize
import Lean.Util.CollectAxioms
#print axioms Nat.fib
#print axioms Int.fib
#print axioms Int.even_iff
#print axioms Int.instDecidablePredEven
#print axioms Peanlib.ENatPowCompare.fibNat
#print axioms Peanlib.ENatPowCompare.nFibIff
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let .ok r := Kernel.isDefEq (← getEnv) {} (mkConst ``Nat.fib) (mkConst ``Peanlib.ENatPowCompare.fibNat) | throwError "error"
  logInfo m!"Nat fib whole function kernel defeq {r}"
set_option pp.all true in
#print Int.fib
