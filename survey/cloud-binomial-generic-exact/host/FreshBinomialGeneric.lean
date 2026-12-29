import BinomialGeneric
import Mathlib.Data.Nat.Choose.Sum
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def depPath (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=
  match queue with
  | [] => false
  | n :: ns =>
    if n == target then true
    else if seen.contains n then depPath env target seen ns
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []
      depPath env target (seen.insert n) (next ++ ns)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Commute.add_pow
  let dst := `Peanlib.BinomialGeneric.commuteBinomial
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Peanlib.Checked.nat_choose_succ_succ.exportedNegative {} depsQueue do throwError "full composed graph absent"
  unless depPath env `Peanlib.Checked.nat_choose_succ_succ.verified {} depsQueue do throwError "PA verified absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  unless rawDeps == #["propext", "Quot.sound", "Classical.choice"] do throwError "unexpected source type dependency"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed let invalid"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.BinomialGeneric.commuteBinomial


run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Commute.add_pow'
  let dst := `Peanlib.BinomialGeneric.commuteBinomialAnti
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Peanlib.Checked.nat_choose_succ_succ.exportedNegative {} depsQueue do throwError "full composed graph absent"
  unless depPath env `Peanlib.Checked.nat_choose_succ_succ.verified {} depsQueue do throwError "PA verified absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  unless rawDeps == #["propext", "Quot.sound", "Classical.choice"] do throwError "unexpected source type dependency"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed let invalid"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.BinomialGeneric.commuteBinomialAnti


run_cmd liftTermElabM do
  let env ← getEnv
  let src := `add_pow
  let dst := `Peanlib.BinomialGeneric.binomial
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Peanlib.Checked.nat_choose_succ_succ.exportedNegative {} depsQueue do throwError "full composed graph absent"
  unless depPath env `Peanlib.Checked.nat_choose_succ_succ.verified {} depsQueue do throwError "PA verified absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  unless rawDeps == #["propext", "Quot.sound", "Classical.choice"] do throwError "unexpected source type dependency"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed let invalid"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.BinomialGeneric.binomial

