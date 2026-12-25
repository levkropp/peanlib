import IntXgcdSupport
import IntXgcdReplay_nat_gcd_greatest
import Lean.Util.CollectAxioms
namespace Peanlib.IntXgcdPort
open Peanlib.IntXgcd Peanlib.Compare
theorem gcd_greatest {a b d:Int} (hp:0≤d) (ha:d∣a) (hb:d∣b) (hd:∀ e:Int,e∣a→e∣b→e∣d) : d=Int.ofNat (Int.gcd a b) :=
  gcdGreatestSignedCF IntXgcdReplay_nat_gcd_greatest.exportedNegative hp ha hb hd
end Peanlib.IntXgcdPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_greatest
  let t ← getConstInfo ``Peanlib.IntXgcdPort.gcd_greatest
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_greatest"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.gcd_greatest
  unless ax.isEmpty do throwError "Axioms in Int.gcd_greatest: {ax}"
  logInfo "exact zero-axiom: Int.gcd_greatest"
