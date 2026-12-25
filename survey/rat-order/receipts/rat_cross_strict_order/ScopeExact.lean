import RatOrderBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatOrderScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge

theorem lt_iff_le_not_ge : ∀ (a b : Rat), rlt a b ↔ rle a b ∧ ¬ rle b a := by
  intro a b
  exact
    by
      have h := Replay.arithmetic (ipos a.num) (ineg a.num) a.den (ipos b.num) (ineg b.num) b.den
      change (crossLeft a b < crossRight a b ↔ crossLeft a b ≤ crossRight a b ∧ ¬ crossRight a b ≤ crossLeft a b) at h
      constructor
      · intro k
        have hk := h.mp ((ratLtCross a b).mp k)
        refine ⟨(ratLeCross a b).mpr hk.1,fun j => hk.2 ?_⟩
        have e := (ratLeCross b a).mp j
        rw [revCross a b,← revCross b a] at e
        exact e
      · rintro ⟨k,j⟩
        apply (ratLtCross a b).mpr (h.mpr ⟨(ratLeCross a b).mp k,fun e => j ?_⟩)
        apply (ratLeCross b a).mpr
        rw [revCross a b,← revCross b a]
        exact e

end Peanlib.RatOrderScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.lt_iff_le_not_ge, ``Peanlib.RatOrderScope.lt_iff_le_not_ge)]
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
