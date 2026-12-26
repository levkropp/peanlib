import DivCardExact
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.div_eq_filter_card
  let saved := `Peanlib.DivCardExact.div_eq_filter_card
  let some (.thmInfo raw) := env.find? source | throwError "original theorem missing"
  let some (.thmInfo clean) := env.find? saved | throwError "saved theorem missing"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst saved) (.bvar 0) false) | throwError "typed let rejected"
  let mut queue := #[saved]
  let mut seen : Std.HashSet Name := {}
  while queue.size > 0 do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == source then throwError "original source theorem used transitively"
    if let some decl := env.find? n then
      queue := queue ++ decl.type.getUsedConstants
      if let some value := decl.value? (allowOpaque := true) then queue := queue ++ value.getUsedConstants
  unless seen.contains `Replay.exportedNegative do throwError "missing actual checked PA export"
  unless seen.contains `Replay.verified do throwError "missing actual checked PA verification"
  unless (← collectAxioms saved).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless rawDeps.contains a do rawDeps:=rawDeps.push a
  IO.println ((toJson (rawDeps.map Name.toString)).compress)
#print axioms Peanlib.DivCardExact.div_eq_filter_card
