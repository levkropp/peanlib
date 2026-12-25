import RatNormalizeBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatNormalizeScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge

theorem divNat_zero : ∀ (n : Nat), nnDivNat n 0=nnzero := by
  intro n
  exact
    by
      let x := nnDivNat n 0
      have h := Replay.arithmetic 0 (nnnum x) (nnden x) rfl (fun _ => ⟨congrArg nnnum (nnDivZero n),congrArg nnden (nnDivZero n)⟩)
      exact nnFields h.1 h.2

end Peanlib.RatNormalizeScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``NNRat.divNat_zero, ``Peanlib.RatNormalizeScope.divNat_zero)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← withTransparency .all (isDefEq original.type saved.type) do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? dest | throwError "proof missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
    let assignment := Expr.letE `checked raw.type (mkConst dest) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
    IO.println s!"RAW_TYPE_DEPS {source} {(toJson rawDeps).compress}"
    logInfo m!"PA exact source type zero axioms: {source}"
