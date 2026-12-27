import Host
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
 match todo with
 | []=>false
 | n::rest=>if n=src then true else if seen.contains n then sourceOccurs env src rest seen else
   let next:=match env.find? n with
   | none=>[]
   | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
   sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
 let env←getEnv
 let src:=`Nat.addSubmonoidClosure_one
 let eqName:=`Peanlib.CloudNatClosureOneSemantic.semantic
 let pfName:=`Peanlib.CloudNatClosureOneSemantic.sourceProof
 let target:=`Peanlib.CloudNatClosureOneSemantic.codedTarget
 let some (.thmInfo raw):=env.find? src | throwError "missing actual source"
 let some (.thmInfo eq):=env.find? eqName | throwError "missing semantic equivalence"
 let some (.thmInfo pf):=env.find? pfName | throwError "missing actual PA-linked source proof"
 let some (.thmInfo coded):=env.find? target | throwError "missing PA target"
 let .ok true:=Kernel.isDefEq env {} raw.type (mkConst `Peanlib.CloudNatClosureOneSemantic.RawTarget) | throwError "raw type mismatch"
 let .ok true:=Kernel.isDefEq env {} raw.type pf.type | throwError "actual source proof type mismatch"
 let .ok _:=Kernel.check env {} (Expr.letE `_checked raw.type (mkConst pfName) (.bvar 0) false) | throwError "actual source proof typed assignment rejected"
 let equivType:=mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.CloudNatClosureOneSemantic.Target)
 let .ok true:=Kernel.isDefEq env {} equivType eq.type | throwError "actual full equivalence type mismatch"
 let .ok _:=Kernel.check env {} (Expr.letE `_checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
 for root in [eqName,pfName,`Peanlib.CloudNatClosureOneSemantic.rawToCoded,`Peanlib.CloudNatClosureOneSemantic.codedToRaw] do
  let some decl:=env.find? root | throwError "missing witness"
  if sourceOccurs env src (((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []) then throwError "source proof occurs transitively"
 for root in [`Replay.exportedNegative,`Replay.verified] do
  unless sourceOccurs env root coded.value.getUsedConstants.toList do throwError "actual PA target proof not reached"
  unless sourceOccurs env root pf.value.getUsedConstants.toList do throwError "actual original source proof not linked to verified PA arithmetic"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 let eqDeps:=(←collectAxioms eqName).map Name.toString
 let codedDeps:=(←collectAxioms target).map Name.toString
 let pfDeps:=(←collectAxioms pfName).map Name.toString
 unless codedDeps.isEmpty do throwError "coded PA theorem has axioms"
 unless eqDeps==#["propext","Classical.choice","Quot.sound"] && pfDeps==#["propext","Classical.choice","Quot.sound"] do throwError "unexpected host semantic/source proof axioms"
 IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
 IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
 IO.println "actual whole original source proof typed assignment accepted; reaches both PA roots; opaque original source absent"
#print axioms Peanlib.CloudNatClosureOneSemantic.semantic
#print axioms Peanlib.CloudNatClosureOneSemantic.codedTarget
#print axioms Peanlib.CloudNatClosureOneSemantic.rawToCoded
#print axioms Peanlib.CloudNatClosureOneSemantic.codedToRaw
#print axioms Peanlib.CloudNatClosureOneSemantic.sourceProof
