import FermatRatEquivReplay
import RatFLTCleanSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.RatFLTClean
theorem graphEquiv (n:Nat) : GF n↔QF n := by
  constructor
  · intro H a b c da db dc x y z DX DY DZ r ap an bp bn cp cn ha hb hc hda hdb hdc hx hy hz hDX hDY hDZ hr hap hbp hcp e
    exact FermatRatEquivReplay.exportedNegative n (fun forward _=>forward H a b c da db dc x y z DX DY DZ r ap an bp bn cp cn ha hb hc hda hdb hdc hx hy hz hDX hDY hDZ hr hap hbp hcp e)
  · intro H a b c x y z ha hb hc hx hy hz e
    exact FermatRatEquivReplay.exportedNegative n (fun _ backward=>backward H a b c x y z ha hb hc hx hy hz e)
theorem exactRat {n:Nat} : NF n↔RF n :=
  ⟨fun h=>ratGraphToNative ((graphEquiv n).mp (toGraph h)),
   fun h=>toNative ((graphEquiv n).mpr (nativeToRatGraph h))⟩
end Peanlib.RatFLTClean
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `fermatLastTheoremFor_iff_rat
  let proof := `Peanlib.RatFLTClean.exactRat
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
