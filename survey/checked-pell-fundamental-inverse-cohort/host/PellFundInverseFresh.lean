import PellFundInverseExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`Pell.IsFundamental.x_mul_y_le_y_mul_x,`Peanlib.PellFundInverseExact.exactCross),
      (`Pell.IsFundamental.mul_inv_y_nonneg,`Peanlib.PellFundInverseExact.exactY),
      (`Pell.IsFundamental.mul_inv_x_pos,`Peanlib.PellFundInverseExact.exactX),
      (`Pell.IsFundamental.mul_inv_x_lt_x,`Peanlib.PellFundInverseExact.exactXLt)]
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
    let needs := if proof == `Peanlib.PellFundInverseExact.exactX || proof == `Peanlib.PellFundInverseExact.exactXLt then
      prior ++ #[`PellPowerAssocLinked.verified,`PellFundInverseOrderReplay.verified,`PellFundInverseOrderReplay.certificate,`PellFundInverseOrderReplay.target,`PellFundInverseOrderReplay.exportedNegative]
    else
      prior ++ #[`PellFundInverseBasicReplay.verified,`PellFundInverseBasicReplay.certificate,`PellFundInverseBasicReplay.target,`PellFundInverseBasicReplay.exportedNegative]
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


#print axioms Peanlib.PellFundInverseExact.exactCross
#print axioms Peanlib.PellFundInverseExact.exactY
#print axioms Peanlib.PellFundInverseExact.exactX
#print axioms Peanlib.PellFundInverseExact.exactXLt
