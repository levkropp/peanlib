import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem mul_div_exact {m k : PNat} (h : pdvd k m) : pmul k (Nat.succPNat (pdiv m k)) = m := Subtype.ext (Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k) (toNDvd h))

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.mul_div_exact, ``Peanlib.PNatArithmeticScope.mul_div_exact)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
