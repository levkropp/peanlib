import Replay
import PellRecurrenceSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem re_pellZd {a:Nat} (a1:1<a) (n:Nat) : (pellZdClean a a1 n).re=Int.ofNat (xnClean a a1 n) := by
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
  exact congrArg (fun p:Nat×Nat=>Int.ofNat p.1) (pairValCF C a (a*a-1) n)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.re_pellZd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.re_pellZd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.re_pellZd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.re_pellZd
 unless ax.isEmpty do throwError "Axioms in Pell.re_pellZd: {ax}"
 logInfo "exact zero-axiom: Pell.re_pellZd"
