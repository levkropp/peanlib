import PrimeBinomialFactor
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
  let src := `add_pow_prime_pow_eq
  let dst := `Peanlib.PrimeBinomialFactor.exact_add_pow_prime_pow_eq
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_add_pow_prime_pow_eq



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `add_pow_prime_pow_eq'
  let dst := `Peanlib.PrimeBinomialFactor.exact_add_pow_prime_pow_eq'
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_add_pow_prime_pow_eq'



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `add_pow_prime_eq
  let dst := `Peanlib.PrimeBinomialFactor.exact_add_pow_prime_eq
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_add_pow_prime_eq



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `add_pow_prime_eq'
  let dst := `Peanlib.PrimeBinomialFactor.exact_add_pow_prime_eq'
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_add_pow_prime_eq'



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `exists_add_pow_prime_pow_eq
  let dst := `Peanlib.PrimeBinomialFactor.exact_exists_add_pow_prime_pow_eq
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_exists_add_pow_prime_pow_eq



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `exists_add_pow_prime_eq
  let dst := `Peanlib.PrimeBinomialFactor.exact_exists_add_pow_prime_eq
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_exists_add_pow_prime_eq



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.Prime.dvd_add_pow_sub_pow_of_dvd
  let dst := `Peanlib.PrimeBinomialFactor.exact_dvd_add_pow_sub_pow_of_dvd
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PrimeBinomialFactor.exact_dvd_add_pow_sub_pow_of_dvd



