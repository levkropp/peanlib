import Replay
import PellRecurrenceSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.Compare
theorem pellZd_succ {a:Nat} (a1:1<a) (n:Nat) : pellZdClean a a1 (n+1)=pMul (pellZdClean a a1 n) ⟨Int.ofNat a,1⟩ := by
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
  have N := nextCF C a (a*a-1) n
  change (⟨Int.ofNat (xnClean a a1 (n+1)), Int.ofNat (ynClean a a1 (n+1))⟩ : Zsqrtd (Int.ofNat (a*a-1))) =
    ⟨Int.ofNat (xnClean a a1 n*a+(a*a-1)*ynClean a a1 n*1), Int.ofNat (xnClean a a1 n*1+ynClean a a1 n*a)⟩
  rw [Nat.mul_one ((a*a-1)*ynClean a a1 n),Nat.mul_one (xnClean a a1 n)]
  exact congrArg₂ (fun x y:Nat=>(⟨Int.ofNat x,Int.ofNat y⟩ : Zsqrtd (Int.ofNat (a*a-1)))) N.1 N.2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pellZd_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pellZd_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pellZd_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pellZd_succ
 unless ax.isEmpty do throwError "Axioms in Pell.pellZd_succ: {ax}"
 logInfo "exact zero-axiom: Pell.pellZd_succ"
