import Replay
import PellSecondSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare
theorem yn_succ_succ {a:Nat} (a1:1<a) (n:Nat) : ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1) := by
  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
  exact (secondCF C a a1 n).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yn_succ_succ
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yn_succ_succ
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yn_succ_succ"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yn_succ_succ
 unless ax.isEmpty do throwError "Axioms in Pell.yn_succ_succ: {ax}"
 logInfo "exact zero-axiom: Pell.yn_succ_succ"
