import Exact
import Lean.Elab.Command
namespace Peanlib.LcmRealFloorSemantic
open Peanlib.LcmUptoView Peanlib.LcmProductValNative Peanlib.WeightedLcmView
open Real
open scoped BigOperators
abbrev Raw : Prop := ∀ n:Nat, Nat.lcmUpto n = ∏ p ∈ Nat.primesLE n, p ^ ⌊Real.log n / Real.log p⌋₊
abbrev Coded : Prop := ∀ n:Nat, cleanLcmUpto n = weighted (fun p=>Nat.pow p (cleanLog p n)) n
theorem codedTarget : Coded := Peanlib.LcmWeightedExact.productLog
abbrev RawInteger : Prop := ∀ n:Nat, Nat.lcmUpto n = ∏ p ∈ Nat.primesLE n, p ^ Nat.log p n
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let clean := mkConst `Peanlib.LcmRealFloorSemantic.Coded
  let native := mkConst `Peanlib.LcmRealFloorSemantic.RawInteger
  let .ok true := Kernel.isDefEq env {} clean native | throwError "coded native product conversion rejected"
  let ty := mkApp2 (mkConst ``Iff) clean native
  let value := mkApp (mkConst ``Iff.rfl) clean
  addDecl (.thmDecl {name := `Peanlib.LcmRealFloorSemantic.integerDefeq, levelParams := [],type := ty,value := value})
theorem rawToCoded : Raw→Coded := by
  intro h
  apply integerDefeq.mpr
  intro n
  rw [h n]
  simp_rw [← natFloor_logb_natCast, ← log_div_log]
theorem codedToRaw : Coded→Raw := by
  intro h n
  rw [integerDefeq.mp h n]
  simp_rw [← natFloor_logb_natCast, ← log_div_log]
theorem closedSemanticEquivalence : Raw↔Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.LcmRealFloorSemantic
#print axioms Peanlib.LcmRealFloorSemantic.integerDefeq
#print axioms Peanlib.LcmRealFloorSemantic.rawToCoded
#print axioms Peanlib.LcmRealFloorSemantic.codedToRaw
#print axioms Peanlib.LcmRealFloorSemantic.codedTarget
#print axioms Peanlib.LcmRealFloorSemantic.closedSemanticEquivalence
