import ScopeExact
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 8000000
run_cmd do
  let env ← getEnv
  let source := `PNat.Coprime.factor_eq_gcd_left
  let proof := `Peanlib.PNatGcdScope.factor_eq_gcd_left
  let expectedPA := `Replay.arithmetic
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  let mut todo : Array Name := #[proof]
  let mut seen : NameSet := {}
  let mut reached := false
  while !todo.isEmpty do
    let current := todo.back!
    todo := todo.pop
    if seen.contains current then continue
    seen := seen.insert current
    let some info := env.find? current | throwError "proof dependency missing"
    let refs := match info with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => {}
    for c in refs do
      if c == source then throwError "source theorem used as proof"
      if c == expectedPA then reached := true
      else if Name.isPrefixOf `Peanlib.PNatGcdScope c || (c.toString.startsWith "_private." && (c.toString.splitOn "Peanlib.PNatGcdScope").length > 1) then todo := todo.push c
  unless reached do throwError "pinned PA export not reached through saved proof group"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved normalized theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let expected : Array String := #["Classical.choice","Quot.sound","propext"]
  unless rawDeps.size == expected.size && expected.all rawDeps.contains do throwError "source type dependencies disagree"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PNatGcdScope.factor_eq_gcd_left

run_cmd do
  let env ← getEnv
  let source := `PNat.Coprime.factor_eq_gcd_right
  let proof := `Peanlib.PNatGcdScope.factor_eq_gcd_right
  let expectedPA := `Replay.arithmetic
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  let mut todo : Array Name := #[proof]
  let mut seen : NameSet := {}
  let mut reached := false
  while !todo.isEmpty do
    let current := todo.back!
    todo := todo.pop
    if seen.contains current then continue
    seen := seen.insert current
    let some info := env.find? current | throwError "proof dependency missing"
    let refs := match info with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => {}
    for c in refs do
      if c == source then throwError "source theorem used as proof"
      if c == expectedPA then reached := true
      else if Name.isPrefixOf `Peanlib.PNatGcdScope c || (c.toString.startsWith "_private." && (c.toString.splitOn "Peanlib.PNatGcdScope").length > 1) then todo := todo.push c
  unless reached do throwError "pinned PA export not reached through saved proof group"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved normalized theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let expected : Array String := #["Classical.choice","Quot.sound","propext"]
  unless rawDeps.size == expected.size && expected.all rawDeps.contains do throwError "source type dependencies disagree"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PNatGcdScope.factor_eq_gcd_right

run_cmd do
  let env ← getEnv
  let source := `PNat.Coprime.factor_eq_gcd_left_right
  let proof := `Peanlib.PNatGcdScope.factor_eq_gcd_left_right
  let expectedPA := `Replay.arithmetic
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  let mut todo : Array Name := #[proof]
  let mut seen : NameSet := {}
  let mut reached := false
  while !todo.isEmpty do
    let current := todo.back!
    todo := todo.pop
    if seen.contains current then continue
    seen := seen.insert current
    let some info := env.find? current | throwError "proof dependency missing"
    let refs := match info with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => {}
    for c in refs do
      if c == source then throwError "source theorem used as proof"
      if c == expectedPA then reached := true
      else if Name.isPrefixOf `Peanlib.PNatGcdScope c || (c.toString.startsWith "_private." && (c.toString.splitOn "Peanlib.PNatGcdScope").length > 1) then todo := todo.push c
  unless reached do throwError "pinned PA export not reached through saved proof group"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved normalized theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let expected : Array String := #["Classical.choice","Quot.sound","propext"]
  unless rawDeps.size == expected.size && expected.all rawDeps.contains do throwError "source type dependencies disagree"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PNatGcdScope.factor_eq_gcd_left_right

run_cmd do
  let env ← getEnv
  let source := `PNat.Coprime.factor_eq_gcd_right_right
  let proof := `Peanlib.PNatGcdScope.factor_eq_gcd_right_right
  let expectedPA := `Replay.arithmetic
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  let mut todo : Array Name := #[proof]
  let mut seen : NameSet := {}
  let mut reached := false
  while !todo.isEmpty do
    let current := todo.back!
    todo := todo.pop
    if seen.contains current then continue
    seen := seen.insert current
    let some info := env.find? current | throwError "proof dependency missing"
    let refs := match info with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => {}
    for c in refs do
      if c == source then throwError "source theorem used as proof"
      if c == expectedPA then reached := true
      else if Name.isPrefixOf `Peanlib.PNatGcdScope c || (c.toString.startsWith "_private." && (c.toString.splitOn "Peanlib.PNatGcdScope").length > 1) then todo := todo.push c
  unless reached do throwError "pinned PA export not reached through saved proof group"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved normalized theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let expected : Array String := #["Classical.choice","Quot.sound","propext"]
  unless rawDeps.size == expected.size && expected.all rawDeps.contains do throwError "source type dependencies disagree"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.PNatGcdScope.factor_eq_gcd_right_right
