import FermatWeakReplay
import FermatWeakSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatWeak
open Peanlib.FermatBasic Peanlib.FermatIntEquiv
theorem graphNat (n:Nat) : GF n↔WN n := by
  constructor
  · intro H a b c x y z ha hb hc hx hy hz e k
    exact FermatWeakReplay.exportedNegative n (fun h _=>h (fun f _=>f H a b c x y z ha hb hc hx hy hz e k))
  · intro H a b c x y z ha hb hc hx hy hz e
    exact FermatWeakReplay.exportedNegative n (fun h _=>h (fun _ bwd=>bwd H a b c x y z ha hb hc hx hy hz e))
theorem graphInt (n:Nat) : GF n↔WZ n := by
  constructor
  · intro H a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp e k
    exact FermatWeakReplay.exportedNegative n (fun _ h=>h (fun f _=>f H a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp e k))
  · intro H a b c x y z ha hb hc hx hy hz e
    exact FermatWeakReplay.exportedNegative n (fun _ h=>h (fun _ bwd=>bwd H a b c x y z ha hb hc hx hy hz e))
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
theorem exactWeak (n:Nat) : List.TFAE [NF n,WNF n,WIF n] :=
  tripleEquiv
    ⟨fun h=>graphWeakNatNative ((graphNat n).mp (toGraph h)),fun h=>toNative ((graphNat n).mpr (nativeWeakNatGraph h))⟩
    ⟨fun h=>graphWeakSignedNative ((graphInt n).mp (toGraph h)),fun h=>toNative ((graphInt n).mpr (nativeWeakSignedGraph h))⟩
end Peanlib.FermatWeak
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `fermatLastTheoremWith'_nat_int_tfae
  let proof := `Peanlib.FermatWeak.exactWeak
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
