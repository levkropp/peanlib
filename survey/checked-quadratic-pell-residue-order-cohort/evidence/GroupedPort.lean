import Replay
import PellResidueOrderSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellResidueOrder Peanlib.Compare
theorem eq_of_xn_modEq_lem3 {a:Nat} (a1:1<a) {i n:Nat} (npos:0<n) : ∀ {j:Nat}, i<j→j≤2*n→j≠n→¬(a=2 ∧ n=1 ∧ i=0 ∧ j=2)→xnClean a a1 i % xnClean a a1 n < xnClean a a1 j % xnClean a a1 n := by
 have C : OrderCert := by
  constructor
  · intro a d n no
    exact Replay.exportedNegative (fun f _=>f a d n no)
  · intro a d i j n xi yi xj yj xn yn ri rj a1 prm npos ij jn hneq hno hi hj hn hri hrj no
    exact Replay.exportedNegative (fun _ f=>f a d i j n xi yi xj yj xn yn ri rj a1 prm npos ij jn hneq hno hi hj hn hri hrj no)
 intro j ij jn hneq hno
 exact monoFullCF C a a1 npos ij jn hneq hno
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_of_xn_modEq_lem3
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_of_xn_modEq_lem3
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_of_xn_modEq_lem3"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_of_xn_modEq_lem3
 unless ax.isEmpty do throwError "Axioms in Pell.eq_of_xn_modEq_lem3: {ax}"
 logInfo "exact zero-axiom: Pell.eq_of_xn_modEq_lem3"
