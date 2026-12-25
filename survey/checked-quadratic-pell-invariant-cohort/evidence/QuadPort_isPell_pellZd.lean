import Replay
import PellInvariantSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem isPell_pellZd {a:Nat} (a1:1<a) (n:Nat) : isPellClean (pellZdClean a a1 n) := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact normIntCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_pellZd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_pellZd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_pellZd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_pellZd
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_pellZd: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_pellZd"
