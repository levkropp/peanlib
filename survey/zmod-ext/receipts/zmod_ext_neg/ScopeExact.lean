import ZModExtBridge
import Arithmetic
import Lean.Util.CollectAxioms

namespace Peanlib.ZModExtScope
open Peanlib.ZModBridge Peanlib.ZModExtBridge

theorem neg_val : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n), (zneg n a).val = if a = zzero n then 0 else n-a.val := by
  intro n hn a
  exact
    by
      have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)
      have e := posNegVal a p
      have z := posZeroVal p
      have h := Replay.arithmetic n a.val (n-a.val) _ (posVal a p) (subRealize n a.val) (remRealize _ _)
      by_cases he : a = zzero n
      · rw [if_pos he]
        exact e.trans (h.1 ((congrArg (@ZMod.val n) he).trans z))
      · rw [if_neg he]
        exact e.trans (h.2 (fun t => he ((posValEq a (zzero n) p).mp (t.trans z.symm))))

theorem val_neg_of_ne_zero : ∀ {n : Nat} [hn : @NeZero Nat ⟨0⟩ n] (a : ZMod n) [ha : @NeZero (ZMod n) ⟨zzero n⟩ a], (zneg n a).val = n-a.val := by
  intro n hn a ha
  exact
    by
      have p := posOfNe (@NeZero.ne Nat ⟨0⟩ n hn)
      have h := Replay.arithmetic n a.val (n-a.val) _ (posVal a p) (subRealize n a.val) (remRealize _ _)
      exact (posNegVal a p).trans (h.2 (fun t => (@NeZero.ne (ZMod n) ⟨zzero n⟩ a ha) ((posValEq a (zzero n) p).mp (t.trans (posZeroVal p).symm))))

end Peanlib.ZModExtScope

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.neg_val, ``Peanlib.ZModExtScope.neg_val), (``ZMod.val_neg_of_ne_zero, ``Peanlib.ZModExtScope.val_neg_of_ne_zero)]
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
