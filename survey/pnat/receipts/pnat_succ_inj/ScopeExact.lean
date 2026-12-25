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

theorem nat_succPNat_inj {n m : Nat} : Nat.succPNat n = Nat.succPNat m ↔ n = m := ⟨fun h => (Replay.arithmetic n m).mp (congrArg PNat.val h), congrArg Nat.succPNat⟩

theorem nat_succPNat_injective : Function.Injective Nat.succPNat := fun _ _ h => (Replay.arithmetic _ _).mp (congrArg PNat.val h)

theorem pnat_natPred_inj {m n : PNat} : m.natPred = n.natPred ↔ m = n := by
  obtain ⟨a, rfl⟩ := eta m
  obtain ⟨b, rfl⟩ := eta n
  exact ⟨congrArg Nat.succPNat, fun h => (Replay.arithmetic a b).mp (congrArg PNat.val h)⟩

theorem pnat_natPred_injective : Function.Injective PNat.natPred := fun _ _ h => pnat_natPred_inj.mp h

theorem pnat_eq {m n : PNat} : (m : Nat) = n → m = n := by
  obtain ⟨a, rfl⟩ := eta m
  obtain ⟨b, rfl⟩ := eta n
  intro h
  exact congrArg Nat.succPNat ((Replay.arithmetic a b).mp h)

theorem pnat_coe_injective : Function.Injective PNat.val := fun _ _ h => pnat_eq h

theorem pnat_coe_inj {m n : PNat} : (m : Nat) = n ↔ m = n := ⟨pnat_eq, congrArg PNat.val⟩

theorem pnat_coe_eq_one_iff {m : PNat} : (m : Nat) = 1 ↔ m = Nat.succPNat 0 := by
  obtain ⟨a, rfl⟩ := eta m
  exact ⟨fun h => congrArg Nat.succPNat ((Replay.arithmetic a 0).mp h), congrArg PNat.val⟩

end Peanlib.PNatScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.succPNat_inj, ``Peanlib.PNatScope.nat_succPNat_inj), (``Nat.succPNat_injective, ``Peanlib.PNatScope.nat_succPNat_injective), (``PNat.natPred_inj, ``Peanlib.PNatScope.pnat_natPred_inj), (``PNat.natPred_injective, ``Peanlib.PNatScope.pnat_natPred_injective), (``PNat.eq, ``Peanlib.PNatScope.pnat_eq), (``PNat.coe_injective, ``Peanlib.PNatScope.pnat_coe_injective), (``PNat.coe_inj, ``Peanlib.PNatScope.pnat_coe_inj), (``PNat.coe_eq_one_iff, ``Peanlib.PNatScope.pnat_coe_eq_one_iff)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
