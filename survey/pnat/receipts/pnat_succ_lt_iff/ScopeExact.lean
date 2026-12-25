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

theorem nat_succPNat_lt_succPNat {m n : Nat} : m.succ < n.succ ↔ m < n := Replay.arithmetic m n

theorem nat_succPNat_strictMono : ∀ ⦃m n : Nat⦄, m < n → m.succ < n.succ := fun _ _ h => (Replay.arithmetic _ _).mpr h

theorem pnat_natPred_lt_natPred {m n : PNat} : m.natPred < n.natPred ↔ (m : Nat) < n := by
  obtain ⟨a, rfl⟩ := eta m
  obtain ⟨b, rfl⟩ := eta n
  exact (Replay.arithmetic a b).symm

theorem pnat_natPred_strictMono : ∀ ⦃m n : PNat⦄, (m : Nat) < n → m.natPred < n.natPred := fun _ _ h => pnat_natPred_lt_natPred.mpr h

end Peanlib.PNatScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.succPNat_lt_succPNat, ``Peanlib.PNatScope.nat_succPNat_lt_succPNat), (``Nat.succPNat_strictMono, ``Peanlib.PNatScope.nat_succPNat_strictMono), (``PNat.natPred_lt_natPred, ``Peanlib.PNatScope.pnat_natPred_lt_natPred), (``PNat.natPred_strictMono, ``Peanlib.PNatScope.pnat_natPred_strictMono)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
