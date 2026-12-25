import ZModExtBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModExtScope
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem val_mul : ∀ {n : Nat} (a b : ZMod n), (zmul n a b).val = (a.val*b.val)%n := by
  intro n a b
  exact
    by
      apply Replay.arithmetic (a.val*b.val) n _ _ _ (remRealize _ _)
      exact Eq.mpr (congrArg (remRel (a.val*b.val) n) (allMulVal a b)) (remRealize _ _)

theorem val_two_eq_two_mod : ∀ (n : Nat), (zcast n 2).val = 2%n := by
  intro n
  exact
    by
      apply Replay.arithmetic 2 n _ _ _ (remRealize 2 n)
      rw [castVal]
      exact remRealize 2 n

theorem neg_val_mod : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n), (zneg n a).val = (n-a.val)%n := by
  intro n hn a
  exact
    by
      apply Replay.arithmetic (n-a.val) n _ _ _ (remRealize _ _)
      exact Eq.mpr (congrArg (remRel (n-a.val) n) (posNegVal a (posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)))) (remRealize _ _)

end Peanlib.ZModExtScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.val_mul, ``Peanlib.ZModExtScope.val_mul), (``ZMod.val_two_eq_two_mod, ``Peanlib.ZModExtScope.val_two_eq_two_mod), (``ZMod.neg_val', ``Peanlib.ZModExtScope.neg_val_mod)]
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
