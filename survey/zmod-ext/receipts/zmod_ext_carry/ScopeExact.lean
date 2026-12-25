import ZModExtBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModExtScope
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem val_add_of_le : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] {a b : ZMod n} (h : n ≤ a.val+b.val), (zadd n a b).val = a.val+b.val-n := by
  intro n hn a b h
  exact
    by
      have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)
      exact (posAddVal a b p).trans (Replay.arithmetic n a.val b.val _ _ (posVal a p) (posVal b p) h (subRealize _ _) (remRealize _ _))

theorem val_add_val_of_le : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] {a b : ZMod n} (h : n ≤ a.val+b.val), a.val+b.val = (zadd n a b).val+n := by
  intro n hn a b h
  exact
    by
      have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)
      have e := (posAddVal a b p).trans (Replay.arithmetic n a.val b.val _ _ (posVal a p) (posVal b p) h (subRealize _ _) (remRealize _ _))
      exact ((subRealize _ _).1 h).symm.trans ((congrArg (n + ·) e.symm).trans (Nat.add_comm _ _))

end Peanlib.ZModExtScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.val_add_of_le, ``Peanlib.ZModExtScope.val_add_of_le), (``ZMod.val_add_val_of_le, ``Peanlib.ZModExtScope.val_add_val_of_le)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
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
