import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem lcm_coe (n m : PNat) : (plcm n m).val = Nat.lcm n.val m.val := Replay.arithmetic n.val m.val (plcm n m).val (Nat.lcm n.val m.val) (lreal n m) (lcmRealize n.val m.val)

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.lcm_coe, ``Peanlib.PNatGcdScope.lcm_coe)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
