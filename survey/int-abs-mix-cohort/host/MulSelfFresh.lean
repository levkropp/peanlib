import MulSelfExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name × Name) := #[
    (`Int.natAbs_eq_iff_mul_self_eq,`Peanlib.SignedMagnitude.magnitude_mul_self_eq,`Replay_int_two_square_eq_iff.exportedNegative,`Peanlib.SignedMagnitude.checked_mul_self_eq),
    (`Int.natAbs_le_iff_mul_self_le,`Peanlib.SignedMagnitude.magnitude_mul_self_le,`Replay_int_two_square_le_iff.exportedNegative,`Peanlib.SignedMagnitude.checked_mul_self_le),
    (`Int.natAbs_lt_iff_mul_self_lt,`Peanlib.SignedMagnitude.magnitude_mul_self_lt,`Replay_int_two_square_lt_iff.exportedNegative,`Peanlib.SignedMagnitude.checked_mul_self_lt)]
  for (source,proof,pa,checked) in pairs do
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo saved) := env.find? proof | throwError "saved missing"
    if saved.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless saved.value.getUsedConstants.contains pa do throwError "PA negative export missing"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut rawDeps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps:=rawDeps.push ax
    unless rawDeps.isEmpty do throwError "raw source type axioms"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "kernel exact type mismatch"
    addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=.const proof []})
    unless (←collectAxioms checked).isEmpty do throwError "raw declaration axioms"
    logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"
