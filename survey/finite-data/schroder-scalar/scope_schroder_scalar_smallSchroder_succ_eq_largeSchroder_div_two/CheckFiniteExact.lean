import FiniteExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := `Nat.smallSchroder_succ_eq_largeSchroder_div_two
  let proof := `Peanlib.ScopeListSum.digits_exact_smallSchroder_succ_eq_largeSchroder_div_two
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  if clean.value.getUsedConstants.contains source then throwError "original theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "unconditional PA export missing"
  for sibling in #[`Peanlib.ScopeListSum.digits_exact_largeSchroder_zero,`Peanlib.ScopeListSum.digits_exact_largeSchroder_one,`Peanlib.ScopeListSum.digits_exact_largeSchroder_two,`Peanlib.ScopeListSum.digits_exact_largeSchroder_succ,`Peanlib.ScopeListSum.digits_exact_even_largeSchroder,`Peanlib.ScopeListSum.digits_exact_smallSchroder_zero,`Peanlib.ScopeListSum.digits_exact_smallSchroder_one,`Peanlib.ScopeListSum.digits_exact_smallSchroder_succ_eq_largeSchroder_div_two,`Peanlib.ScopeListSum.digits_exact_two_mul_smallSchroder_succ ] do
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
#print axioms Peanlib.ScopeListSum.digits_exact_smallSchroder_succ_eq_largeSchroder_div_two
