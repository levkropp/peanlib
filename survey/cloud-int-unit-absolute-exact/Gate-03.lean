import AbsolutePort
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ (c.value? (allowOpaque := true) |>.map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)

run_cmd liftTermElabM do
 let env ← getEnv
 let src := `abs_unit_intCast
 let dst := `Peanlib.UnitAbs.absUnitIntCast
 let some (.thmInfo raw) := env.find? src | throwError "source missing"
 let some (.thmInfo clean) := env.find? dst | throwError "saved proof missing"
 let lev:=raw.levelParams.map Level.param
 unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity"
 let proofExpr:=mkConst dst lev
 let ct:=clean.type.instantiateLevelParams clean.levelParams lev
 for n in [`NatUnitReplay.exportedNegative,`NatUnitReplay.verified,`Peanlib.UnitAbs.natMulOne] do
  unless sourceOccurs env n [dst] do throwError "actual PA replay missing: {n}"
 for n in [`abs_unit_intCast,`AbsoluteValue.map_units_int,`AbsoluteValue.map_units_intCast,`AbsoluteValue.map_units_int_smul,`AbsoluteValue.map_neg,`AbsoluteValue.map_one,`Int.units_eq_one_or] do
  if sourceOccurs env n [dst] then throwError "source proof dependency {n}"
 unless (←collectAxioms dst).isEmpty do throwError "saved proof has axioms"
 let mut axes : Array String := #[]
 for c in raw.type.getUsedConstants do
  for a in ←collectAxioms c do
   unless axes.contains a.toString do axes:=axes.push a.toString
 let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "literal full source type not defeq"
 IO.println ((toJson axes).compress)
 let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "typed fresh assignment fails"
#print axioms Peanlib.UnitAbs.absUnitIntCast
