import FinExactNormalized
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`Nat.binaryRec_decreasing,`Peanlib.FinGcdNormalized.exact_0,`Peanlib.FinGcdNormalized.checked_0)]
  for (source, proof, checked) in pairs do
    try
      let env ← getEnv
      let some (.thmInfo raw) := env.find? source | throwError "source missing"
      let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
      if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
      unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
      let proofDeps ← collectAxioms proof
      unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
      let mut rawDeps : Array String := #[]
      for c in raw.type.getUsedConstants do
        for ax in ← collectAxioms c do
          unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
      let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected type conversion"
      let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
      let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
      IO.println ((toJson (source.toString,rawDeps)).compress)
    catch e =>
      throw e
#print axioms Peanlib.FinGcdNormalized.exact_0
