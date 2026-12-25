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
private def pmul (a b : PNat) : PNat :=
  ⟨(a : Nat) * (b : Nat), Nat.mul_pos a.2 b.2⟩
private def pdvd (a b : PNat) : Prop := ∃ c : PNat, b = pmul a c
private def ndvd (a b : Nat) : Prop := ∃ c : Nat, b = a * c

theorem pnat_dvd_antisymm {m n : PNat} : pdvd m n → pdvd n m → m = n := by
  obtain ⟨a, rfl⟩ := eta m
  obtain ⟨b, rfl⟩ := eta n
  rintro ⟨c, hc⟩ ⟨d, hd⟩
  exact Subtype.ext (Replay.arithmetic a b ⟨(c : Nat), (congrArg PNat.val hc).symm⟩ ⟨(d : Nat), (congrArg PNat.val hd).symm⟩)

end Peanlib.PNatScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.dvd_antisymm, ``Peanlib.PNatScope.pnat_dvd_antisymm)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
