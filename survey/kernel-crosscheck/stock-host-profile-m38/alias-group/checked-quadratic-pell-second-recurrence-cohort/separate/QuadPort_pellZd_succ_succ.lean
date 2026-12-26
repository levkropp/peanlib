import Replay
import PellSecondSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem pellZd_succ_succ {a:Nat} (a1:1<a) (n:Nat) : pAdd (pellZdClean a a1 (n+2)) (pellZdClean a a1 n)=pMul ⟨Int.ofNat (2*a),0⟩ (pellZdClean a a1 (n+1)) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact secondZdCF C a a1 n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pellZd_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pellZd_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pellZd_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pellZd_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.pellZd_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.pellZd_succ_succ"
