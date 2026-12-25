import ArithmeticBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.PNatArithmeticScope
open Peanlib.PNatGcdBridge Peanlib.PNatArithmeticBridge

theorem exists_eq_succ_of_ne_one : ∀ {n : PNat} (_ : n ≠ Nat.succPNat 0), ∃ k : PNat, n = padd k (Nat.succPNat 0) := by
  intro n h
  obtain ⟨a,rfl⟩ := eta n
  obtain ⟨z,e⟩ := Replay.arithmetic a (fun e => h (Subtype.ext e))
  exact ⟨Nat.succPNat z,Subtype.ext e⟩

end Peanlib.PNatArithmeticScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.exists_eq_succ_of_ne_one, ``Peanlib.PNatArithmeticScope.exists_eq_succ_of_ne_one)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
