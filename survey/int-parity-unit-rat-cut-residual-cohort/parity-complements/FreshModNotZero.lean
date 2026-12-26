import ParityComplements
import Lean.Util.CollectAxioms
open Lean Elab Command
-- Traverse all declaration signatures and values, including opaque definitions.
private partial def containsSource (env : Environment) (source : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n :: ns =>
    if n == source then true
    else if seen.contains n then containsSource env source ns seen
    else
      let extra := match env.find? n with
        | some c => c.type.getUsedConstants.toList ++ (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants.toList | none => [])
        | none => []
      containsSource env source (extra ++ ns) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.emod_two_ne_zero
  let proof := `Peanlib.IntParityComplements.emod_two_ne_zero
  let checked := `Peanlib.IntParityComplements.emod_two_ne_zero_checked
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if containsSource env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive excluded source dependency"
  unless containsSource env `Replay.exportedNegative clean.value.getUsedConstants.toList do throwError "PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  unless rawDeps.isEmpty do throwError "unexpected raw type axioms: {rawDeps}"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type mismatch"
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "raw exact declaration not axiom-free"
#print axioms Peanlib.IntParityComplements.emod_two_ne_zero
#print axioms Peanlib.IntParityComplements.emod_two_ne_zero_checked
