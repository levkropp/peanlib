from pathlib import Path
rows=[
 ('Pos','Pos','Multiset.countP_cons_of_pos','rawToPos','posToRaw','codedPos'),
 ('Neg','Neg','Multiset.countP_cons_of_neg','rawToNeg','negToRaw','codedNeg'),
 ('Add','Add','Multiset.countP_cons','rawToAdd','addToRaw','codedAdd'),
 ('Self','Pos','Multiset.count_cons_self','rawToSelf','selfToRaw','codedPos'),
 ('Ne','Neg','Multiset.count_cons_of_ne','rawToNe','neToRaw','codedNeg'),
 ('Count','Add','Multiset.count_cons','rawToCount','countToRaw','codedAdd'),
 ('Bound','Bound','Multiset.count_le_count_cons','rawToBound','boundToRaw','codedBound')]
ns='Peanlib.CloudMultisetPrefix'
root=Path('.work/multiset-prefix/receipt')
for raw,code,src,fw,bw,ct in rows:
 p=root / (raw+'Fresh.lean')
 p.write_text('''import Host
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
''' + f'''  let src := `{src}
  let rawName := `{ns}.Raw{raw}
  let eqName := `{ns}.equiv{raw}
  let target := `{ns}.{ct}
  let fw := `{ns}.{fw}
  let bw := `{ns}.{bw}
  let native := `{ns}.sourceProof{raw}
  let code := mkConst `{ns}.Coded{code}
''' + '''  let .some (.thmInfo raw) := env.find? src | throwError "actual pinned theorem absent"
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
''' + '\n'.join('#print axioms '+ns+'.'+t for t in ['equiv'+raw,ct,fw,bw,'sourceProof'+raw])+'\n')
 (root / (raw+'Raw.lean')).write_text('import Mathlib.Data.Multiset.Count\nimport Lean.Util.CollectAxioms\n#check @'+src+'\n#print axioms '+src+'\n')
