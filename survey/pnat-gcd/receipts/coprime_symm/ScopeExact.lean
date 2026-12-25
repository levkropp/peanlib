import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem coprime_symm {m n : PNat} : pco m n → pco n m := fun h => (creal n m).mp (Replay.arithmetic m.val n.val ((creal m n).mpr h))

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Coprime.symm, ``Peanlib.PNatGcdScope.coprime_symm)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
