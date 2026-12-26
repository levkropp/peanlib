import Replay
import PellClassifierSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellClassifier Peanlib.Compare
theorem modEq_of_xn_modEq {a:Nat} (a1:1<a) {i j n:Nat} (ipos:0<i) (hin:i≤n) (h:sameMod (xnClean a a1 n) (xnClean a a1 j) (xnClean a a1 i)) : sameMod (4*n) j i ∨ sameMod (4*n) (j+i) 0 := by
  have C : ClassifierCert := by
    refine ⟨?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n i j xi yi xj yj xn yn a1 prm ipos hin h hi hj hn ne no
      exact Replay.exportedNegative (fun _ f=>f a d n i j xi yi xj yj xn yn a1 prm ipos hin h hi hj hn ne no)
  exact classifierCF C a a1 ipos hin h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.modEq_of_xn_modEq
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.modEq_of_xn_modEq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.modEq_of_xn_modEq"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.modEq_of_xn_modEq
 unless ax.isEmpty do throwError "Axioms in Pell.modEq_of_xn_modEq: {ax}"
 logInfo "exact zero-axiom: Pell.modEq_of_xn_modEq"
