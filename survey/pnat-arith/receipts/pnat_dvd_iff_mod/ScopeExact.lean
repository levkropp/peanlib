import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem dvd_iff_mod {k m : PNat} : pdvd k m ↔ pmod m k = k := by
  have h := Replay.arithmetic m.val k.val (pdiv m k) (pmod m k).val (divRealize m k)
  exact ⟨fun d => Subtype.ext (h.mp (toNDvd d)), fun e => fromNDvd (h.mpr (congrArg PNat.val e))⟩

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.dvd_iff', ``Peanlib.PNatArithmeticScope.dvd_iff_mod)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
