import Replay
import PellPowerSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPower Peanlib.Compare
theorem xn_ge_a_pow {a:Nat} (a1:1<a) (n:Nat) : Nat.pow a n≤xnClean a a1 n := by
  have C : PowerCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a n no))
    · intro a d n p x y hp hx no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d n p x y hp hx no))
  exact powerBoundCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_ge_a_pow
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_ge_a_pow
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_ge_a_pow"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_ge_a_pow
 unless ax.isEmpty do throwError "Axioms in Pell.xn_ge_a_pow: {ax}"
 logInfo "exact zero-axiom: Pell.xn_ge_a_pow"
