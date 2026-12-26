import HostBasic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Mathlib.Meta.NormNum.natPow_zero_natMod_succ_succ
  let proof := `Peanlib.NatNormReflect.exact_powzero_big
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof transitively"
    unless seen.contains c do
      seen := seen.insert c
      if let some decl := env.find? c then
        let more := decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
        pending := more ++ pending
  for dependency in [`Peanlib.NatNormReflect.certified,`Replay.exportedNegative,`Replay.verified] do
    unless seen.contains dependency do throwError "actual PA or prior component missing transitively: {dependency}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion of whole actual source"
  unless rawDeps.isEmpty do throwError "direct original source type has dependencies"
  let direct := `Peanlib.NatNormReflect.fresh_exact_powzero_big
  addDecl (.thmDecl {name:=direct,levelParams:=[],type:=raw.type,value:=mkConst proof})
  unless (← collectAxioms direct).isEmpty do throwError "fresh direct original declaration has axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatNormReflect.exact_powzero_big

#print axioms Peanlib.NatNormReflect.fresh_exact_powzero_big
