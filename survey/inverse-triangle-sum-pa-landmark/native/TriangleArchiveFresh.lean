import TriangleHost
import Archive.Wiedijk100Theorems.InverseTriangleSum
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Theorems100.inverse_triangle_sum
  let proofName := `Peanlib.InverseTriangle.sourceProof
  let eqName := `Peanlib.InverseTriangle.semantic
  let target := `Peanlib.InverseTriangle.codedTarget
  let some (.thmInfo raw) := env.find? src | throwError "actual Archive source unavailable"
  let some (.thmInfo pf) := env.find? proofName | throwError "native proof unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type pf.type | throwError "actual original source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `_checked raw.type (mkConst proofName) (.bvar 0) false) | throwError "actual raw type assignment rejected"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.InverseTriangle.Target)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "actual raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `_checked equivType (mkConst eqName) (.bvar 0) false) | throwError "actual equivalence typed assignment rejected"
  for name in [proofName,eqName,`Peanlib.InverseTriangle.rawToCoded,`Peanlib.InverseTriangle.codedToRaw] do
    let some decl := env.find? name | throwError "missing semantic witness"
    if sourceOccurs env src (((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []) then throwError "source proof occurs transitively"
  let some (.thmInfo coded) := env.find? target | throwError "missing PA theorem"
  for root in [`Replay.exportedNegative,`Replay.verified] do
    unless sourceOccurs env root coded.value.getUsedConstants.toList do throwError "actual PA target proof not reached"
    unless sourceOccurs env root pf.value.getUsedConstants.toList do throwError "native source proof not linked to PA"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let pfDeps := (← collectAxioms proofName).map Name.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "actual PA proof is not axiom-free"
  for ax in pfDeps ++ eqDeps do
    unless #["propext","Classical.choice","Quot.sound"].contains ax do throwError "unapproved host axiom"
  IO.println (toJson (rawDeps,pfDeps,eqDeps,codedDeps)).compress
  IO.println "fresh actual Archive source typed assignment and complete semantic equivalence accepted; source theorem absent transitively (opaque included)"
#print axioms Peanlib.InverseTriangle.sourceProof
#print axioms Peanlib.InverseTriangle.semantic
#print axioms Peanlib.InverseTriangle.rawToCoded
#print axioms Peanlib.InverseTriangle.codedToRaw
#print axioms Peanlib.InverseTriangle.total
#print axioms Peanlib.InverseTriangle.codedTarget
