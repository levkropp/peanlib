import Replay
import PellRecurrenceSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem pell_val {a:Nat} (a1:1<a) (n:Nat) : pellClean a a1 n=(xnClean a a1 n,ynClean a a1 n) := by
  have C : PellCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a d no
      exact Replay.exportedNegative (fun f0 _ => f0 a d no)
    · intro a d x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d x y p no))
    · intro a d n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d n x y p no)))
    · intro a d n no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => f3 a d n no))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => f4 a d n x y z w p q no)))))
    · intro a d n x y z w p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 t4 => t4 a d n x y z w p q no)))))
  exact pairValCF C a (a*a-1) n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pell_val
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pell_val
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pell_val"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pell_val
 unless ax.isEmpty do throwError "Axioms in Pell.pell_val: {ax}"
 logInfo "exact zero-axiom: Pell.pell_val"
