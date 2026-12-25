import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem one_coprime {n : PNat} : pco (Nat.succPNat 0) n := (creal (Nat.succPNat 0) n).mp ((Replay.arithmetic n.val).mpr (fun h => h))

theorem coprime_one {n : PNat} : pco n (Nat.succPNat 0) := (creal n (Nat.succPNat 0)).mp (flipC ((Replay.arithmetic n.val).mpr (fun h => h)))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.one_coprime, ``Peanlib.PNatGcdScope.one_coprime), (``PNat.coprime_one, ``Peanlib.PNatGcdScope.coprime_one)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
