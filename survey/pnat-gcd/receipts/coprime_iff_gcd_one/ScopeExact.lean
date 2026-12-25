import Bridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatGcdScope
open Peanlib.PNatGcdBridge

theorem coprime_coe {m n : PNat} : Nat.gcd m.val n.val = 1 ↔ pco m n := by
  have h := Replay.arithmetic m.val n.val (pgcd m n).val (greal m n)
  exact ⟨fun e => (creal m n).mp (h.mpr e), fun c => h.mp ((creal m n).mpr c)⟩

end Peanlib.PNatGcdScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.coprime_coe, ``Peanlib.PNatGcdScope.coprime_coe)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
