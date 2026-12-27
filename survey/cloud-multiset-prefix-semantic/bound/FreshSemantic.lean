import Host
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n :: rest =>
    if n = src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next ++ rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Multiset.count_le_count_cons
  let rawName := `Peanlib.CloudMultisetPrefix.RawBound
  let eqName := `Peanlib.CloudMultisetPrefix.equivBound
  let target := `Peanlib.CloudMultisetPrefix.codedBound
  let fw := `Peanlib.CloudMultisetPrefix.rawToBound
  let bw := `Peanlib.CloudMultisetPrefix.boundToRaw
  let native := `Peanlib.CloudMultisetPrefix.sourceProofBound
  let code := mkConst `Peanlib.CloudMultisetPrefix.CodedBound
  let .some (.thmInfo raw) := env.find? src | throwError "actual pinned theorem absent"
  let lv := raw.levelParams.map Level.param
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst rawName lv) | throwError "full raw source mismatch"
  let .ok false := Kernel.isDefEq env {} raw.type code | throwError "expected semantic boundary"
  let eqType := mkApp2 (mkConst ``Iff) raw.type code
  let .ok _ := Kernel.check env {} (Expr.letE `checked eqType (mkConst eqName lv) (.bvar 0) false) | throwError "fresh raw-to-coded assignment rejected"
  let .ok _ := Kernel.check env {} (Expr.letE `checkedNative raw.type (mkConst native lv) (.bvar 0) false) | throwError "fresh native original source assignment rejected"
  for d in [eqName, target, fw, bw, native] do
    if sourceOccurs env src [d] then throwError "original theorem reached transitively: {d}"
  for d in [`Replay.exportedNegative, `Replay.verified] do
    unless sourceOccurs env d [target] do throwError "coded target does not reach {d}"
    unless sourceOccurs env d [native] do throwError "native source proof does not reach {d}"
  let mut rawDeps : Array String := #[]
  for d in raw.type.getUsedConstants do
    for a in ← collectAxioms d do
      unless rawDeps.contains a.toString do rawDeps := rawDeps.push a.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded target has axioms"
  IO.println (toJson (rawDeps, (eqDeps, codedDeps))).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  IO.println "fresh actual native original source typed proof accepted; Replay.exportedNegative and Replay.verified reached"
#print axioms Peanlib.CloudMultisetPrefix.equivBound
#print axioms Peanlib.CloudMultisetPrefix.codedBound
#print axioms Peanlib.CloudMultisetPrefix.rawToBound
#print axioms Peanlib.CloudMultisetPrefix.boundToRaw
#print axioms Peanlib.CloudMultisetPrefix.sourceProofBound
