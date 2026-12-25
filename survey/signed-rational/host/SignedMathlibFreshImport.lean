import SignedMathlibAlias
#print axioms Peanlib.AsMathlib.signed_natabs_surjective
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let original ← getConstInfo ``Int.natAbs_surjective
  let saved ← getConstInfo ``Peanlib.AsMathlib.signed_natabs_surjective
  unless ← isDefEq original.type saved.type do
    throwError "Fresh import type mismatch"
  logInfo "Fresh import preserved exact source type."
