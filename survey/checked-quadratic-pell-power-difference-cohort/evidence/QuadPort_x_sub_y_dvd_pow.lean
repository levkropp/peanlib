import Replay
import PellPowerDifferenceSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPowerDifference Peanlib.Compare
theorem x_sub_y_dvd_pow {a:Nat} (a1:1<a) (b n:Nat) : (2*(a:Int)*b-(b:Int)*b-1) ∣ (ynClean a a1 n:Int)*((a:Int)-b)+(Nat.pow b n:Nat)-(xnClean a a1 n:Int) := by
  have C : PowerDvdCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro b n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f b n no))
    · intro a d b prm n x y p hp hpw no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d b prm n x y p hp hpw no))
  exact dvdCF C a a1 b n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.x_sub_y_dvd_pow
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.x_sub_y_dvd_pow
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.x_sub_y_dvd_pow"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.x_sub_y_dvd_pow
 unless ax.isEmpty do throwError "Axioms in Pell.x_sub_y_dvd_pow: {ax}"
 logInfo "exact zero-axiom: Pell.x_sub_y_dvd_pow"
