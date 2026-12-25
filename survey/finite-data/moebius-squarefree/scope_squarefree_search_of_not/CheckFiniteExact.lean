import FiniteExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := `ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  let proof := `Peanlib.ScopeListSum.digits_exact_of_not
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  if clean.value.getUsedConstants.contains source then throwError "original theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "unconditional PA export missing"
  for sibling in #[`Peanlib.ScopeListSum.digits_exact_sq_search,`Peanlib.ScopeListSum.digits_exact_of_sq,`Peanlib.ScopeListSum.digits_exact_of_not,`Peanlib.ScopeListSum.digits_exact_one,`Peanlib.ScopeListSum.digits_exact_values,`Peanlib.ScopeListSum.digits_exact_sq_of,`Peanlib.ScopeListSum.digits_exact_abs_sq,`Peanlib.ScopeListSum.digits_exact_sq,`Peanlib.ScopeListSum.digits_exact_abs,`Peanlib.ScopeListSum.digits_exact_abs_le,`Peanlib.ScopeListSum.digits_exact_ne_sq,`Peanlib.ScopeListSum.digits_exact_ne_values ] do
    if sibling != proof && clean.value.getUsedConstants.contains sibling then throwError "comparison theorem depends on a sibling target"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ScopeListSum.digits_exact_of_not
