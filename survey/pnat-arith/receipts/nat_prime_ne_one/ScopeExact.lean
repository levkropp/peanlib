import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem prime_ne_one {p : PNat} : pPrime p → p ≠ Nat.succPNat 0 := fun h e => Replay.arithmetic p.val ((primeRealize p.val).mpr h) (congrArg PNat.val e)

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Prime.ne_one, ``Peanlib.PNatArithmeticScope.prime_ne_one)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
