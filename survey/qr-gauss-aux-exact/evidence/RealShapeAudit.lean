import GaussAuxExact
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
open Finset Nat
open scoped Nat
namespace ZMod
def actualShape : Prop := ∀ (p : ℕ) [hp : Fact p.Prime] {a : ℤ} (hap : (a : ZMod p) ≠ 0),
    (a ^ (p / 2) : ZMod p) =
      ((-1) ^ #{x ∈ Ico 1 (p / 2).succ | p / 2 < (a * x.cast : ZMod p).val} :)
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.defnInfo raw) := env.find? `ZMod.actualShape | throwError "source shape missing"
  let some (.thmInfo proof) := env.find? `Peanlib.GaussAuxExact.gauss_lemma_aux | throwError "proof missing"
  let .ok k := Kernel.isDefEq env {} raw.value proof.type | throwError "kernel error"
  IO.println s!"Kernel defeq: {k}"
  forallTelescope raw.value fun xs tgt => do
    forallTelescope proof.type fun ys saved => do
      let saved := saved.replaceFVars ys xs
      IO.println s!"raw tgt: {← ppExpr tgt}"
      IO.println s!"saved tgt: {← ppExpr saved}"
      let ra := tgt.getAppArgs; let sa := saved.getAppArgs
      for i in [:ra.size] do
        if i < sa.size then
          let a := ra[i]!;let b := sa[i]!
          let ok ← isDefEq a b
          IO.println s!"arg {i}: {ok}"
          unless ok do
            withOptions (fun o=>o.setBool `pp.all true) do
              IO.println s!"raw {← ppExpr a}"
              IO.println s!"save {← ppExpr b}"
end ZMod
