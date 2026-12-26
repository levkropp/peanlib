import Replay
import PellPowerBoundSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPowerBound Peanlib.Compare
theorem eq_pow_of_pell_lem {a b n:Nat} (hb:b≠0) (hn:n≠0) (h:Nat.pow b n<a) : ((Nat.pow b n:Nat):Int) < 2*(a:Int)*b-(b:Int)*b-1 := by
  have C : PowerBoundCert := by
    refine ⟨?_,?_⟩
    · intro b n no
      exact Replay.exportedNegative (fun f _=>f b n no)
    · intro a b n z hb hn h hp no
      exact Replay.exportedNegative (fun _ f=>f a b n z hb hn h hp no)
  exact boundCF C hb hn h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_pow_of_pell_lem
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_pow_of_pell_lem
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_pow_of_pell_lem"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_pow_of_pell_lem
 unless ax.isEmpty do throwError "Axioms in Pell.eq_pow_of_pell_lem: {ax}"
 logInfo "exact zero-axiom: Pell.eq_pow_of_pell_lem"
