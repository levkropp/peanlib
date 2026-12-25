import GraphBridge
import Mathlib.NumberTheory.PrimeCounting
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.totient) (mkConst `Peanlib.Compare.phiNat) | throwError "totient not kernel-defeq"
  IO.println "totient defeq true"
  IO.println ((toJson ((←collectAxioms `Nat.totient).map Name.toString)).compress)
#print axioms Peanlib.Compare.phiNat

