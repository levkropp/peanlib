import Replay
import PellInvariantSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare
theorem pell_eqz {a:Nat} (a1:1<a) (n:Nat) : xzClean a a1 n*xzClean a a1 n-Int.ofNat (a*a-1)*yzClean a a1 n*yzClean a a1 n=1 := by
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
 let s ← getConstInfo ``Pell.pell_eqz
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pell_eqz
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pell_eqz"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pell_eqz
 unless ax.isEmpty do throwError "Axioms in Pell.pell_eqz: {ax}"
 logInfo "exact zero-axiom: Pell.pell_eqz"
