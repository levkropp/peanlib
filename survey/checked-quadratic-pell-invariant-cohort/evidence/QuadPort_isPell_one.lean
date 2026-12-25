import Replay
import PellInvariantSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem isPell_one {a:Nat} (a1:1<a) : isPellClean (⟨Int.ofNat a,1⟩:Zsqrtd (Int.ofNat (a*a-1))) := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact normOneCF C a a1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_one
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_one
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_one"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_one
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_one: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_one"
