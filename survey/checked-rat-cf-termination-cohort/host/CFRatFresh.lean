import CFRatExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[
    (`GenContFract.IntFractPair.of_inv_fr_num_lt_num_of_pos,`Peanlib.CFRatExact.exactInv),
    (`GenContFract.IntFractPair.stream_succ_nth_fr_num_lt_nth_fr_num_rat,`Peanlib.CFRatExact.exactDecrease),
    (`GenContFract.IntFractPair.stream_nth_fr_num_le_fr_num_sub_n_rat,`Peanlib.CFRatExact.exactBound),
    (`GenContFract.IntFractPair.exists_nth_stream_eq_none_of_rat,`Peanlib.CFRatExact.exactNone),
    (`GenContFract.terminates_of_rat,`Peanlib.CFRatExact.exactTerm)]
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
    let needs := if proof == `Peanlib.CFRatExact.exactInv then
      #[`RatCFPriorReplay.arithmetic,`RatCFPriorReplay.verified,`RatCFPriorReplay.certificate,`RatCFPriorReplay.target]
    else #[`Replay.verified,`Replay.certificate,`Replay.target,`Replay.exportedNegative,`Peanlib.CFGraphSupport.checked,`RatCFPriorReplay.arithmetic,`RatCFPriorReplay.verified,`RatCFPriorReplay.certificate,`RatCFPriorReplay.target]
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
    logInfo m!"CFRAW {source} {rawDeps}; actual fresh source absent transitively; full PA reached; visited {visited.size}"
#print axioms Peanlib.CFRatExact.exactInv
#print axioms Peanlib.CFRatExact.exactDecrease
#print axioms Peanlib.CFRatExact.exactBound
#print axioms Peanlib.CFRatExact.exactNone
#print axioms Peanlib.CFRatExact.exactTerm
