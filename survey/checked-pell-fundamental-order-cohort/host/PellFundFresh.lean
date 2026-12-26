import PellFundExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`Pell.IsFundamental.x_pos,`Peanlib.PellFundExact.exactX),
      (`Pell.IsFundamental.d_pos,`Peanlib.PellFundExact.exactD),
      (`Pell.IsFundamental.d_nonsquare,`Peanlib.PellFundExact.exactNS),
      (`Pell.IsFundamental.x_le_x,`Peanlib.PellFundExact.exactXLe),
      (`Pell.IsFundamental.y_le_y,`Peanlib.PellFundExact.exactYLe),
      (`Pell.IsFundamental.subsingleton,`Peanlib.PellFundExact.exactUnique)]
  for (source,proof) in pairs do
    let some (.thmInfo raw) := env.find? source | throwError "original missing {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "saved missing {proof}"
    let mut queue := #[proof]
    let mut visited : Std.HashSet Name := {}
    while queue.size > 0 do
      let n := queue.back!
      queue := queue.pop
      if visited.contains n then continue
      visited := visited.insert n
      for (s,_) in pairs do
        if n == s then throwError "original source proof used transitively: {n}"
      if let some d := env.find? n then
        queue := queue ++ d.type.getUsedConstants
        if let some value := d.value? (allowOpaque := true) then
          queue := queue ++ value.getUsedConstants
    let prior := #[`PellPriorReplay.verified,`PellPriorReplay.exportedNegative]
    let needs := if proof == `Peanlib.PellFundExact.exactYLe || proof == `Peanlib.PellFundExact.exactUnique then
      prior ++ #[`PellFundOrderReplay.verified,`PellFundOrderReplay.certificate,`PellFundOrderReplay.target,`PellFundOrderReplay.exportedNegative]
    else
      prior ++ #[`PellFundBasicReplay.verified,`PellFundBasicReplay.certificate,`PellFundBasicReplay.target,`PellFundBasicReplay.exportedNegative]
    for need in needs do
      unless visited.contains need do throwError "actual PA proof lineage missing: {need} for {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms: {proof}"
    let mut rawDeps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps := rawDeps.push ax
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "exact source type mismatch"
    let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "actual fresh typed source assignment failed"
    logInfo m!"PELLRAW {source} {rawDeps}; actual fresh source absent transitively; full PA reached; visited {visited.size}"

#print axioms Peanlib.PellFundExact.exactX
#print axioms Peanlib.PellFundExact.exactD
#print axioms Peanlib.PellFundExact.exactNS
#print axioms Peanlib.PellFundExact.exactXLe
#print axioms Peanlib.PellFundExact.exactYLe
#print axioms Peanlib.PellFundExact.exactUnique
