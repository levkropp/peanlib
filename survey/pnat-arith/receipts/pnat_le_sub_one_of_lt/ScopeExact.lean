import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem le_sub_one_of_lt {a b : PNat} (hab : a.val < b.val) : a.val ≤ (psub b (Nat.succPNat 0)).val := Replay.arithmetic a.val b.val (psub b (Nat.succPNat 0)).val a.2 hab (subRealize b (Nat.succPNat 0))

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.le_sub_one_of_lt, ``Peanlib.PNatArithmeticScope.le_sub_one_of_lt)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
