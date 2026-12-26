import Replay
import PellSolutionSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSolution Peanlib.Compare
theorem eq_pell {a:Nat} (a1:1<a) {x y:Nat} (hp:x*x-(a*a-1)*y*y=1) : ∃ n, x=xnClean a a1 n ∧ y=ynClean a a1 n := by
  have C : SolutionCert := by
    refine ⟨?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d a1 prm y x hp no
      exact Replay.exportedNegative (fun _ f=>f a d a1 prm y x hp no)
  exact completeCF C a a1 hp
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_pell
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_pell
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_pell"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_pell
 unless ax.isEmpty do throwError "Axioms in Pell.eq_pell: {ax}"
 logInfo "exact zero-axiom: Pell.eq_pell"
