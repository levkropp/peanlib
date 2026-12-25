import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem sub_coe (a b : PNat) : (psub a b).val = ite (b.val < a.val) (a.val-b.val) 1 := by
  have h := Replay.arithmetic a.val b.val (a.val-b.val) (psub a b).val (normalSubRealize a.val b.val) (subRealize a b)
  by_cases e : b.val < a.val
  · rw [if_pos e]
    exact h.1 e
  · rw [if_neg e]
    exact h.2 (Nat.le_of_not_gt e)

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.sub_coe, ``Peanlib.PNatArithmeticScope.sub_coe)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
