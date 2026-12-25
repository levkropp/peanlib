import RatOrderBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatOrderScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge

theorem nn_lt_def : ∀ {p q : NNQ}, nnlt p q ↔ nnnum p*nnden q<nnnum q*nnden p := by
  intro p q
  exact
    (nnLtRaw p q).trans (Replay.arithmetic (nnnum p) (nnden p) (nnnum q) (nnden q))

theorem coe_lt_coe : ∀ {p q : NNQ}, rlt p.val q.val ↔ nnlt p q := by
  intro p q
  exact
    let h := (nnLtRaw p q).trans (Replay.arithmetic (nnnum p) (nnden p) (nnnum q) (nnden q)); h.trans h.symm

end Peanlib.RatOrderScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``NNRat.lt_def, ``Peanlib.RatOrderScope.nn_lt_def), (``NNRat.coe_lt_coe, ``Peanlib.RatOrderScope.coe_lt_coe)]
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
