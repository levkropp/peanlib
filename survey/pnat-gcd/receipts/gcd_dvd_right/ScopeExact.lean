import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem gcd_dvd_right (n m : PNat) : pdvd (pgcd n m) m := fromNDvd (Replay.arithmetic n.val m.val (pgcd n m).val (greal n m))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.gcd_dvd_right, ``Peanlib.PNatGcdScope.gcd_dvd_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
