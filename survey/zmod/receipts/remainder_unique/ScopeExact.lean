import ZModBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModScope
open Peanlib.ZModBridge

theorem val_natCast : ∀ (n a : Nat), (zcast n a).val = a % n := by
  intro n a
  exact
    by
      apply Replay.arithmetic a n _ _ _ (remRealize a n)
      rw [castVal]
      exact remRealize a n

theorem val_one_eq_one_mod : ∀ (n : Nat), (zone n).val = 1 % n := by
  intro n
  exact
    by
      apply Replay.arithmetic 1 n _ _ _ (remRealize 1 n)
      rw [oneVal]
      exact remRealize 1 n

theorem val_add : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a b : ZMod n), (zadd n a b).val = (a.val+b.val)%n := by
  intro n hn a b
  exact
    by
      apply Replay.arithmetic (a.val+b.val) n _ _ _ (remRealize _ _)
      exact Eq.mpr (congrArg (remRel (a.val+b.val) n) (posAddVal a b (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)))) (remRealize _ _)

end Peanlib.ZModScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.val_natCast, ``Peanlib.ZModScope.val_natCast), (``ZMod.val_one_eq_one_mod, ``Peanlib.ZModScope.val_one_eq_one_mod), (``ZMod.val_add, ``Peanlib.ZModScope.val_add)]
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
