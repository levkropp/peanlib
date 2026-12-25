import Mathlib.Data.Int.Order.Lemmas
import Lean.Util.CollectAxioms
def cabs (x:Int) : Int := max x (-x)
def cabs' (x:Int) : Int := if x≤-x then -x else x
def rawabs (x:Int) : Int := |x|
#print axioms cabs
#print axioms cabs'
#print axioms rawabs
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for n in [``cabs,``cabs'] do
    let .ok b:=Kernel.isDefEq (← getEnv) {} (mkConst ``rawabs) (mkConst n) | throwError "kernel error"
    logInfo m!"rawabs defeq {n}: {b}"
