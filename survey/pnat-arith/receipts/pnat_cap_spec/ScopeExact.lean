import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem toPNat_zero : pcap 0 = Nat.succPNat 0 := Subtype.ext ((Replay.arithmetic 0 (pcap 0).val (capRealize 0)).1 rfl)

theorem toPNat_coe_all : ∀ n : Nat, (pcap n).val = ite (0 < n) n 1 := by
  intro n
  have h := Replay.arithmetic n (pcap n).val (capRealize n)
  by_cases p : 0 < n
  · rw [if_pos p]
    exact h.2 (Nat.ne_of_gt p)
  · rw [if_neg p]
    exact h.1 (Nat.eq_zero_of_not_pos p)

theorem toPNat_coe_pos {n : Nat} : 0 < n → (pcap n).val = n := fun h => (Replay.arithmetic n (pcap n).val (capRealize n)).2 (Nat.ne_of_gt h)

theorem coe_toPNat (n : PNat) : pcap n.val = n := Subtype.ext ((Replay.arithmetic n.val (pcap n.val).val (capRealize n.val)).2 (Nat.ne_of_gt n.2))

theorem succPNat_natPred (n : PNat) : Nat.succPNat n.natPred = n := Subtype.ext ((Replay.arithmetic n.val (pcap n.val).val (capRealize n.val)).2 (Nat.ne_of_gt n.2))

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.toPNat'_zero, ``Peanlib.PNatArithmeticScope.toPNat_zero), (``Nat.toPNat'_coe, ``Peanlib.PNatArithmeticScope.toPNat_coe_all), (``PNat.toPNat'_coe, ``Peanlib.PNatArithmeticScope.toPNat_coe_pos), (``PNat.coe_toPNat', ``Peanlib.PNatArithmeticScope.coe_toPNat), (``PNat.succPNat_natPred, ``Peanlib.PNatArithmeticScope.succPNat_natPred)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
