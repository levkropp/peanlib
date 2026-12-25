import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem prime_one_lt {p : PNat} : pPrime p → 1 < p.val := fun h => Replay.arithmetic p.val ((primeRealize p.val).mpr h)

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Prime.one_lt, ``Peanlib.PNatArithmeticScope.prime_one_lt)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
