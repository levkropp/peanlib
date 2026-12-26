import Replay
import PellDivisibilitySupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellDivisibility Peanlib.Compare
theorem y_mul_dvd {a:Nat} (a1:1<a) (n k:Nat) : ynClean a a1 n ∣ ynClean a a1 (n*k) := by
  have C : DivCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m x y p k z w q no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d m x y p k z w q no))
    · intro a d m n x y z w a1 prm p q no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d m n x y z w a1 prm p q no))
  exact mulDvdCF C a a1 n k
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.y_mul_dvd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.y_mul_dvd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.y_mul_dvd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.y_mul_dvd
 unless ax.isEmpty do throwError "Axioms in Pell.y_mul_dvd: {ax}"
 logInfo "exact zero-axiom: Pell.y_mul_dvd"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellDivisibility Peanlib.Compare
theorem y_dvd_iff {a:Nat} (a1:1<a) (m n:Nat) : ynClean a a1 m ∣ ynClean a a1 n ↔ m ∣ n := by
  have C : DivCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m x y p k z w q no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d m x y p k z w q no))
    · intro a d m n x y z w a1 prm p q no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d m n x y z w a1 prm p q no))
  exact dvdIffCF C a a1 m n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.y_dvd_iff
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.y_dvd_iff
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.y_dvd_iff"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.y_dvd_iff
 unless ax.isEmpty do throwError "Axioms in Pell.y_dvd_iff: {ax}"
 logInfo "exact zero-axiom: Pell.y_dvd_iff"
