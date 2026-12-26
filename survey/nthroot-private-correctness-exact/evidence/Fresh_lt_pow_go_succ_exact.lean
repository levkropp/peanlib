import Host
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.str (Name.str (Name.num `_private.Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas 0) "Nat") "nthRoot") "lt_pow_go_succ")
  unless source.toString == "_private.Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas.0.Nat.nthRoot.lt_pow_go_succ" do throwError "source name mismatch"
  let proof := `Peanlib.NthRootPrivate.lt_pow_go_succ_exact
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
  for dependency in [`Peanlib.NthRootPrivate.certified,`Replay.exportedNegative,`Replay.verified,`Peanlib.NthRootPrivate.correctSep] do
    unless seen.contains dependency do throwError "actual PA or prior component missing transitively: {dependency}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion of whole actual source"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NthRootPrivate.lt_pow_go_succ_exact
