import Replay
import PellInvariantSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem pell_eq {a:Nat} (a1:1<a) (n:Nat) : xnClean a a1 n*xnClean a a1 n-(a*a-1)*ynClean a a1 n*ynClean a a1 n=1 := by
  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
  exact natSubOne (normNatCF C a a1 n)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pell_eq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pell_eq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pell_eq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pell_eq
 unless ax.isEmpty do throwError "Axioms in Pell.pell_eq: {ax}"
 logInfo "exact zero-axiom: Pell.pell_eq"
