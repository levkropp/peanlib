import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem dvd_gcd {m n k : PNat} (hm : pdvd k m) (hn : pdvd k n) : pdvd k (pgcd m n) := fromNDvd (Replay.arithmetic m.val n.val (pgcd m n).val k.val (greal m n) (toNDvd hm) (toNDvd hn))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.dvd_gcd, ``Peanlib.PNatGcdScope.dvd_gcd)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
