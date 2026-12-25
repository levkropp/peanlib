import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem dvd_lcm_left (n m : PNat) : pdvd n (plcm n m) := fromNDvd (Replay.arithmetic n.val m.val (plcm n m).val (lreal n m))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.dvd_lcm_left, ``Peanlib.PNatGcdScope.dvd_lcm_left)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
