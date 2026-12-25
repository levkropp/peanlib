import Mathlib.Data.Int.Interval
import Lean.Util.CollectAxioms
def rawFTIco (a b:Int) : Nat := Fintype.card (Set.Ico a b)
def cleanIco (a b:Int) : Nat := ((List.range (b-a).toNat).map (fun n=>a+Int.ofNat n)).length
#print axioms Int.le_total
#print axioms rawFTIco
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let .ok x:=Kernel.isDefEq (← getEnv) {} (mkConst ``rawFTIco) (mkConst ``cleanIco) | throwError "kernel error"
 logInfo m!"Fintype whole count kernel defeq: {x}"
set_option pp.all true in
#print rawFTIco
