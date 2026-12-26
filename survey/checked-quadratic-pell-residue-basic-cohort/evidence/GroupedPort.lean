import Replay
import PellResidueSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellResidue Peanlib.Compare
theorem eq_of_xn_modEq_lem1 {a:Nat} (a1:1<a) {i n:Nat} : ∀ {j:Nat}, i<j→j<n→xnClean a a1 i % xnClean a a1 n < xnClean a a1 j % xnClean a a1 n := by
  have C : ResidueCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d i j n x y z w xm ym ri rj a1 ij jn hi hj hn hri hrj no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d i j n x y z w xm ym ri rj a1 ij jn hi hj hn hri hrj no))
    · intro a d n x y z w a1 prm h0 h1 eq no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d n x y z w a1 prm h0 h1 eq no))
  intro j ij jn
  exact monoSmallCF C a a1 ij jn
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_of_xn_modEq_lem1
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_of_xn_modEq_lem1
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_of_xn_modEq_lem1"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_of_xn_modEq_lem1
 unless ax.isEmpty do throwError "Axioms in Pell.eq_of_xn_modEq_lem1: {ax}"
 logInfo "exact zero-axiom: Pell.eq_of_xn_modEq_lem1"

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellResidue Peanlib.Compare
theorem eq_of_xn_modEq_lem2 {a:Nat} (a1:1<a) {n:Nat} (h:2*xnClean a a1 n=xnClean a a1 (n+1)) : a=2 ∧ n=0 := by
  have C : ResidueCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d i j n x y z w xm ym ri rj a1 ij jn hi hj hn hri hrj no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d i j n x y z w xm ym ri rj a1 ij jn hi hj hn hri hrj no))
    · intro a d n x y z w a1 prm h0 h1 eq no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d n x y z w a1 prm h0 h1 eq no))
  exact doubleNextCF C a a1 h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_of_xn_modEq_lem2
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_of_xn_modEq_lem2
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_of_xn_modEq_lem2"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_of_xn_modEq_lem2
 unless ax.isEmpty do throwError "Axioms in Pell.eq_of_xn_modEq_lem2: {ax}"
 logInfo "exact zero-axiom: Pell.eq_of_xn_modEq_lem2"
