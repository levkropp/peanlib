import RatOrderBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatOrderScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge

theorem num_pos : ∀ {a : Rat}, 0<a.num ↔ rlt rzero a := by
  intro a
  exact
    (signedLt 0 a.num).trans ((Replay.arithmetic (ipos a.num) (ineg a.num) a.den).trans (ratLtCross rzero a).symm)

theorem nn_num_pos : ∀ {q : NNQ}, 0<nnnum q ↔ nnlt nnzero q := by
  intro q
  exact
    by
      have h := Replay.arithmetic (nnnum q) 0 (nnden q)
      have e : (0 < nnnum q) ↔ (0+0 < 0+nnnum q) := by rw [Nat.zero_add,Nat.zero_add]
      exact e.trans (h.trans (nnPosRaw q).symm)

end Peanlib.RatOrderScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.num_pos, ``Peanlib.RatOrderScope.num_pos), (``NNRat.num_pos, ``Peanlib.RatOrderScope.nn_num_pos)]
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
