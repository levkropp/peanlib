import Mathlib.Data.PNat.Basic
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatScope
private theorem eta (n : PNat) : ∃ a : Nat, n = Nat.succPNat a := by
  cases n with
  | mk n h =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a => exact ⟨a, rfl⟩

theorem pnat_natPred_add_one (n : PNat) : n.natPred + 1 = n := by
  obtain ⟨a, rfl⟩ := eta n
  exact Replay.arithmetic a

end Peanlib.PNatScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.natPred_add_one, ``Peanlib.PNatScope.pnat_natPred_add_one)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
