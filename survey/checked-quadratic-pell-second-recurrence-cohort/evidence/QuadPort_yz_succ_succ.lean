import Replay
import PellSecondSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem yz_succ_succ {a:Nat} (a1:1<a) (n:Nat) : yzClean a a1 (n+2)=Int.ofNat (2*a)*yzClean a a1 (n+1)-yzClean a a1 n := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondIntCF C a a1 n).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yz_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yz_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yz_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yz_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.yz_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.yz_succ_succ"
