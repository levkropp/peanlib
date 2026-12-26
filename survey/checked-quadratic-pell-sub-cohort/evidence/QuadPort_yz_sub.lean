import Replay
import PellSubSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSub Peanlib.Compare
theorem yz_sub {a:Nat} (a1:1<a) {m n:Nat} (h:n≤m) : yzClean a a1 (m-n)=xzClean a a1 n*yzClean a a1 m-xzClean a a1 m*yzClean a a1 n := by
  have C : SubCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m n k x y u v z w prm hk hx hy hz no
      exact Replay.exportedNegative (fun _ f=>f a d m n k x y u v z w prm hk hx hy hz no)
  exact (subIntCF C a a1 h).2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.yz_sub
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.yz_sub
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.yz_sub"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.yz_sub
 unless ax.isEmpty do throwError "Axioms in Pell.yz_sub: {ax}"
 logInfo "exact zero-axiom: Pell.yz_sub"
