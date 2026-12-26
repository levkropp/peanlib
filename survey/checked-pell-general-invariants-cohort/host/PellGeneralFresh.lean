import PellGeneralExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[
    (`Pell.Solution₁.eq_zero_of_d_neg,`Peanlib.PellGeneralExact.exactNeg),
    (`Pell.Solution₁.x_ne_zero,`Peanlib.PellGeneralExact.exactXNonzero),
    (`Pell.Solution₁.y_ne_zero_of_one_lt_x,`Peanlib.PellGeneralExact.exactYNonzero),
    (`Pell.Solution₁.d_pos_of_one_lt_x,`Peanlib.PellGeneralExact.exactDPos),
    (`Pell.Solution₁.d_nonsquare_of_one_lt_x,`Peanlib.PellGeneralExact.exactDNonsquare),
    (`Pell.Solution₁.eq_one_of_x_eq_one,`Peanlib.PellGeneralExact.exactOne),
    (`Pell.Solution₁.eq_one_or_neg_one_iff_y_eq_zero,`Peanlib.PellGeneralExact.exactTrivial)]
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
    for need in #[`Replay.verified,`Replay.certificate,`Replay.target,`Replay.arithmetic,`PellPriorReplay.verified,`PellPriorReplay.certificate,`PellPriorReplay.target,`PellPriorReplay.exportedNegative] do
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
#print axioms Peanlib.PellGeneralExact.exactNeg
#print axioms Peanlib.PellGeneralExact.exactXNonzero
#print axioms Peanlib.PellGeneralExact.exactYNonzero
#print axioms Peanlib.PellGeneralExact.exactDPos
#print axioms Peanlib.PellGeneralExact.exactDNonsquare
#print axioms Peanlib.PellGeneralExact.exactOne
#print axioms Peanlib.PellGeneralExact.exactTrivial
