import IntDivGraph
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Group.Int.Even
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.SignedDiv
open Peanlib.SignedEncoding Peanlib.SignedCongr
theorem parity_auto_int_emod_two_eq_zero_or_one (x:Int) : x%2=0 ∨ x%2=1 := by
  obtain ⟨r,e,hr,_⟩ := remRep x 2 (Nat.succ_pos 1)
  by_cases h:r=0
  · exact Or.inl (e.trans (congrArg Int.ofNat h))
  · exact Or.inr (e.trans (congrArg Int.ofNat (Replay_parity_auto_b08834f2b77d044a.exportedNegative r ((negLeIff r.succ 2).mpr hr) h)))
end Peanlib.SignedDiv

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.emod_two_eq_zero_or_one
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_emod_two_eq_zero_or_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.emod_two_eq_zero_or_one"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_emod_two_eq_zero_or_one
  unless ax.isEmpty do throwError "Axioms in Int.emod_two_eq_zero_or_one: {ax}"
  logInfo "exact zero-axiom: Int.emod_two_eq_zero_or_one"
