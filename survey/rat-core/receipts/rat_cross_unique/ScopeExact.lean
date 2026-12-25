import RatCoreBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.RatCoreScope
open Peanlib.RatCoreBridge

theorem ext_num_den : ∀ {p q : NNQ} (hn : nnnum p=nnnum q) (hd : nnden p=nnden q), p=q := by
  intro p q hn hd
  exact
    by
      have cross : nnnum p*nnden q = nnnum q*nnden p := (congrArg (· * nnden q) hn).trans (congrArg (nnnum q * ·) hd.symm)
      have h := Replay.arithmetic (nnnum p) (nnnum q) (nnden p) (nnden q) (reducedRealize _ _ p.val.reduced) (reducedRealize _ _ q.val.reduced) (denPos p.val) (denPos q.val) cross
      exact nnFields h.1 h.2

theorem ext_num_den_iff : ∀ {p q : NNQ}, p=q ↔ nnnum p=nnnum q ∧ nnden p=nnden q := by
  intro p q
  exact
    by
      constructor
      · intro e; exact ⟨congrArg nnnum e,congrArg nnden e⟩
      · rintro ⟨hn,hd⟩
        have cross : nnnum p*nnden q = nnnum q*nnden p := (congrArg (· * nnden q) hn).trans (congrArg (nnnum q * ·) hd.symm)
        have h := Replay.arithmetic (nnnum p) (nnnum q) (nnden p) (nnden q) (reducedRealize _ _ p.val.reduced) (reducedRealize _ _ q.val.reduced) (denPos p.val) (denPos q.val) cross
        exact nnFields h.1 h.2

end Peanlib.RatCoreScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``NNRat.ext_num_den, ``Peanlib.RatCoreScope.ext_num_den), (``NNRat.ext_num_den_iff, ``Peanlib.RatCoreScope.ext_num_den_iff)]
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
