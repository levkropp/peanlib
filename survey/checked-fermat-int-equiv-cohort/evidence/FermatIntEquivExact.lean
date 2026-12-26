import FermatIntEquivReplay
import FermatIntEquivSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatIntEquiv
open Peanlib.FermatBasic Peanlib.Compare
theorem graphEquiv (n:Nat) : GF n↔ZF n := by
  constructor
  · intro H a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp e
    exact FermatIntEquivReplay.exportedNegative n (fun forward _=>forward H a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp e)
  · intro H a b c x y z ha hb hc hx hy hz e
    exact FermatIntEquivReplay.exportedNegative n (fun _ backward=>backward H a b c x y z ha hb hc hx hy hz e)
theorem exactInt {n:Nat} : NF n↔IF n :=
  ⟨fun h=>signedToNative ((graphEquiv n).mp (toGraph h)),
   fun h=>toNative ((graphEquiv n).mpr (nativeToSigned h))⟩
end Peanlib.FermatIntEquiv
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `fermatLastTheoremFor_iff_int
  let proof := `Peanlib.FermatIntEquiv.exactInt
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
