import IntXgcdSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem gcd_eq_gcd_ab (x y:Int) : Int.ofNat (Int.gcd x y)=x*Int.gcdA x y+y*Int.gcdB x y :=
  signedBezoutCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative x y
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_eq_gcd_ab
  let t ← getConstInfo ``Peanlib.IntXgcdPort.gcd_eq_gcd_ab
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_eq_gcd_ab"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.gcd_eq_gcd_ab
  unless ax.isEmpty do throwError "Axioms in Int.gcd_eq_gcd_ab: {ax}"
  logInfo "exact zero-axiom: Int.gcd_eq_gcd_ab"
