import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem lcm_dvd {m n k : PNat} (hm : pdvd m k) (hn : pdvd n k) : pdvd (plcm m n) k := fromNDvd (Replay.arithmetic m.val n.val (plcm m n).val k.val (lreal m n) (toNDvd hm) (toNDvd hn))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.lcm_dvd, ``Peanlib.PNatGcdScope.lcm_dvd)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
