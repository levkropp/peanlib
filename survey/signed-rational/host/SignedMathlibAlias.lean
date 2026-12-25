import Mathlib.Data.Int.Basic
import SignedNatAbsPort
import Lean.Util.CollectAxioms

namespace Peanlib.AsMathlib
theorem signed_natabs_surjective : Function.Surjective Int.natAbs :=
  Peanlib.SignedEncoding.certified_Int_natAbs_surjective
end Peanlib.AsMathlib

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let original ← getConstInfo ``Int.natAbs_surjective
  let saved ← getConstInfo ``Peanlib.AsMathlib.signed_natabs_surjective
  unless ← isDefEq original.type saved.type do
    throwError "Exact imported Mathlib type mismatch"
  let ax ← collectAxioms ``Peanlib.AsMathlib.signed_natabs_surjective
  unless ax.isEmpty do throwError "Axioms in PA-derived port: {ax}"
  logInfo "Exact imported Int.natAbs_surjective source type matched; zero axioms."
#print axioms Peanlib.AsMathlib.signed_natabs_surjective
