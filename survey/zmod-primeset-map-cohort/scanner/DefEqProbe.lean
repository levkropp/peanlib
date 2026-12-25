import ZModPrimeSetSupport
import Lean.Util.CollectAxioms
def rawPrimeSetMem (n p:Nat) : Prop := p∈n.primeFactors
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let .ok v := Kernel.isDefEq env {} (mkConst `rawPrimeSetMem) (mkConst `Peanlib.ZModPrimeFinite.cleanPrimeSetMem) | throwError "kernel conversion error"
  logInfo m!"whole primeFactors membership defeq: {v}; clean axioms {← collectAxioms `Peanlib.ZModPrimeFinite.cleanPrimeSetMem}"
