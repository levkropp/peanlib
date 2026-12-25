import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem gcd_mul_lcm (n m : PNat) : pmul (pgcd n m) (plcm n m) = pmul n m := Subtype.ext (Replay.arithmetic n.val m.val (pgcd n m).val (plcm n m).val (greal n m) (lreal n m))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.gcd_mul_lcm, ``Peanlib.PNatGcdScope.gcd_mul_lcm)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
