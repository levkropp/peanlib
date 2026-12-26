import Replay
import PellOrderSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare
theorem n_lt_xn {a:Nat} (a1:1<a) (n:Nat) : n<xnClean a a1 n := by
  have C : OrderCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f0 _ => f0 a d n no)
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => f1 a d a1 n x y p no))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => f2 a d a1 n x y p no)))
    · intro a d a1 n x y p no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => f3 a d a1 n x y p no))))
    · intro a d a1 n m x y z w mn p q no
      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 t3 => t3 a d a1 n m x y z w mn p q no))))
  exact xgtCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.n_lt_xn
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.n_lt_xn
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.n_lt_xn"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.n_lt_xn
 unless ax.isEmpty do throwError "Axioms in Pell.n_lt_xn: {ax}"
 logInfo "exact zero-axiom: Pell.n_lt_xn"
