import Mathlib.Data.Int.Order.Units
import ZModXgcdSupport
import Lean.Util.CollectAxioms
open Peanlib.ZModInt Peanlib.ZModBridge
def rawU := Intˣ
def cleanU := zunits 0
def rawMul (u v:Intˣ) : Intˣ := u*v
def cleanMul (u v:cleanU) : cleanU := @Mul.mul cleanU (@Units.instMul _ (zmonoid 0)) u v
#print axioms rawU
#print axioms cleanU
#print axioms cleanMul
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let .ok b := Kernel.isDefEq (← getEnv) {} (mkConst ``rawU) (mkConst ``cleanU) | throwError "kernel error"
  logInfo m!"rawU defeq cleanU: {b}"
  let .ok a := Kernel.isDefEq (← getEnv) {} (mkConst ``rawMul) (mkConst ``cleanMul) | throwError "kernel error"
  logInfo m!"rawMul defeq cleanMul: {a}"
#check @Units.ext
#check @Units.instPow
#check @Units.instInv
#check @Units.instDiv
#check @Units.instOne
set_option pp.all true in
#check @Int.units_pow_eq_pow_mod_two
