import ExactTri
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `padicValRat.add_eq_of_lt
  let proof := `Peanlib.RatValuation.addOfLtExact
  let some (.thmInfo raw) := env.find? source | throwError "missing source declaration"
  let some (.thmInfo clean) := env.find? proof | throwError "missing saved theorem"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "missing natural PA interpretation"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let some (.defnInfo cert) := env.find? `Peanlib.RatValuation.addCert | throwError "missing clean addition certificate alias"
  let some (.thmInfo normCert) := env.find? `Peanlib.Checked.RatAddCert.arithmetic | throwError "missing rational normalization PA witness"
  let some (.thmInfo mulVal) := env.find? `Peanlib.RatValuation.valMul | throwError "missing auxiliary valuation multiplication"
  let some (.thmInfo mulGraph) := env.find? `Peanlib.Checked.ValMulBridge.original | throwError "missing auxiliary graph"
  unless clean.type.getUsedConstants.contains `Peanlib.RatValuation.addCert && cert.value.getUsedConstants.contains `Peanlib.Checked.RatAddCert.arithmetic && normCert.value.getUsedConstants.contains `Peanlib.Checked.RatAddCert.verified do throwError "actual normalized type auxiliary PA linkage absent"
  unless mulVal.value.getUsedConstants.contains `Peanlib.Checked.ValMulBridge.original && mulGraph.value.getUsedConstants.contains `Peanlib.Checked.ValMul.exportedNegative do throwError "auxiliary valuation PA linkage absent"
  let some (.thmInfo parent) := env.find? `Peanlib.RatValuation.addEqMinExact | throwError "missing exact parent theorem"
  unless clean.value.getUsedConstants.contains `Peanlib.RatValuation.addEqMinExact do throwError "parent exact proof linkage absent"
  let some (.thmInfo triMin) := env.find? `Peanlib.RatValuation.triMinLeft | throwError "missing triangular PA inequality theorem"
  let some (.thmInfo triLower) := env.find? `Peanlib.RatValuation.triLower | throwError "missing triangular lower bound PA theorem"
  let some (.thmInfo coords) := env.find? `Peanlib.RatValuation.addCoords | throwError "missing scaling coordinates"
  let some (.thmInfo scale) := env.find? `Peanlib.RatValuation.scaledVal | throwError "missing actual scaling theorem"
  unless parent.value.getUsedConstants.contains `Peanlib.RatValuation.triMinLeft && triMin.value.getUsedConstants.contains `Peanlib.RatValuation.triLower && triLower.value.getUsedConstants.contains `Peanlib.Structural.original do throwError "primary PA triangular proof linkage absent"
  unless parent.value.getUsedConstants.contains `Peanlib.RatValuation.addCoords && coords.value.getUsedConstants.contains `Peanlib.RatValuation.scaledVal && scale.value.getUsedConstants.contains `Peanlib.RatValuation.valMul do throwError "actual scaling auxiliary proof linkage absent"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact source type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.RatValuation.addOfLtExact
