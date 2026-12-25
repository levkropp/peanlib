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

theorem pnat_dvd_one_iff (n : PNat) : pdvd n (Nat.succPNat 0) ↔ n = Nat.succPNat 0 := by
  obtain ⟨a, rfl⟩ := eta n
  constructor
  · rintro ⟨c, hc⟩
    exact Subtype.ext ((Replay.arithmetic a).mp ⟨(c : Nat), (congrArg PNat.val hc).symm⟩)
  · intro e
    have h : a.succ = 1 := congrArg PNat.val e
    obtain ⟨q, hq⟩ := (Replay.arithmetic a).mpr h
    cases q with
    | zero => exact False.elim ((Nat.noConfusion (show 0 = 1 from hq)) : False)
    | succ t => exact ⟨Nat.succPNat t, Subtype.ext hq.symm⟩

end Peanlib.PNatScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.dvd_one_iff, ``Peanlib.PNatScope.pnat_dvd_one_iff)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
