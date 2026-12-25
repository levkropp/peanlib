import DerivesCompose
import SubBinding
open Lean Lean4Lean
namespace DerivesBinding
run_cmd do
  let env ← getEnv
  for (n,c) in DerivesCompose.sigRows do
    let some ci := env.find? n | throwError "missing source signature {n}"
    unless ci.levelParams.length==c.uvars do throwError "universe arity mismatch {n}"
    let t := SubBinding.rawExpr ci.levelParams c.type
    let .ok _ := Kernel.check env {} t | throwError "model signature ill typed {n}"
    let .ok true := Kernel.isDefEq env {} t ci.type | throwError "actual signature mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "axiom dependency {n}"
    logInfo m!"{n}: exact stock type, zero axioms"
end DerivesBinding