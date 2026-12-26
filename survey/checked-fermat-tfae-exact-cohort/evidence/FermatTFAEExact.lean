import FermatTFAEReplay
import FermatTFAESupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.RatFLTClean
theorem graphInt (n:Nat) : GF n↔ZF n := by
  constructor
  · intro H a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp e
    exact FermatTFAEReplay.exportedNegative n (fun h _=>h (fun forward _=>forward H a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp e))
  · intro H a b c x y z ha hb hc hx hy hz e
    exact FermatTFAEReplay.exportedNegative n (fun h _=>h (fun _ backward=>backward H a b c x y z ha hb hc hx hy hz e))
theorem graphRat (n:Nat) : GF n↔QF n := by
  constructor
  · intro H a b c da db dc x y z DX DY DZ r ap an bp bn cp cn ha hb hc hda hdb hdc hx hy hz hDX hDY hDZ hr hap hbp hcp e
    exact FermatTFAEReplay.exportedNegative n (fun _ h=>h (fun forward _=>forward H a b c da db dc x y z DX DY DZ r ap an bp bn cp cn ha hb hc hda hdb hdc hx hy hz hDX hDY hDZ hr hap hbp hcp e))
  · intro H a b c x y z ha hb hc hx hy hz e
    exact FermatTFAEReplay.exportedNegative n (fun _ h=>h (fun _ backward=>backward H a b c x y z ha hb hc hx hy hz e))
theorem tripleEquiv {A B C : Prop} (ab:A↔B) (ac:A↔C) : List.TFAE [A,B,C] := by
  intro x hx y hy
  have fromA : ∀ p ∈ [A,B,C], A↔p := by
    intro p hp
    cases hp with
    | head => exact Iff.rfl
    | tail _ hp =>
      cases hp with
      | head => exact ab
      | tail _ hp =>
        cases hp with
        | head => exact ac
        | tail _ hp => cases hp
  exact (fromA x hx).symm.trans (fromA y hy)
theorem exactTFAE (n:Nat) : List.TFAE [NF n,IF n,RF n] :=
  tripleEquiv
    ⟨fun h=>signedToNative ((graphInt n).mp (toGraph h)),fun h=>toNative ((graphInt n).mpr (nativeToSigned h))⟩
    ⟨fun h=>ratGraphToNative ((graphRat n).mp (toGraph h)),fun h=>toNative ((graphRat n).mpr (nativeToRatGraph h))⟩
end Peanlib.RatFLTClean
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `fermatLastTheoremWith_nat_int_rat_tfae
  let proof := `Peanlib.RatFLTClean.exactTFAE
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
