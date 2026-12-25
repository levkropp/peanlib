import RatOrderBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatOrderScope
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge

theorem nonpos_iff_eq_zero : ∀ (q : NNQ), nnle q nnzero ↔ q=nnzero := by
  intro q
  exact
    by
      constructor
      · intro h
        have e := (nnNonposRaw q).mp h
        rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_mul] at e
        have hs := Replay.arithmetic (nnnum q) (nnden q) (reducedRealize _ _ q.val.reduced) e
        exact nnZeroOfAbsDen hs.1 hs.2
      · intro e; subst q; rfl

end Peanlib.RatOrderScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``NNRat.nonpos_iff_eq_zero, ``Peanlib.RatOrderScope.nonpos_iff_eq_zero)]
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
