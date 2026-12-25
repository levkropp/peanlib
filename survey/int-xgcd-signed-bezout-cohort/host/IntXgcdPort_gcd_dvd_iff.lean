import IntXgcdSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem gcd_dvd_iff {a b:Int} {n:Nat} : Int.gcd a b∣n↔∃ x y:Int,Int.ofNat n=a*x+b*y :=
  gcdDvdLinearCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_dvd_iff
  let t ← getConstInfo ``Peanlib.IntXgcdPort.gcd_dvd_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_dvd_iff"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.gcd_dvd_iff
  unless ax.isEmpty do throwError "Axioms in Int.gcd_dvd_iff: {ax}"
  logInfo "exact zero-axiom: Int.gcd_dvd_iff"
