from pathlib import Path
import sys,json
src=Path(__file__).parent
work=Path(sys.argv[1]);mode=sys.argv[2]
names={'one':'ZMod.addOrderOf_one','characteristic':'ZMod.ringChar_zmod_n','modulus':'ZMod.addOrderOf_coe','input':"ZMod.addOrderOf_coe'"}
source=names[mode];ns='Peanlib.CloudZModOrderSemantic'
assert (work/'Replay.lean').exists()
host=(src/(mode+'Host.lean')).read_text().replace('end Peanlib.CloudZModOrderSemantic','theorem sourceProof : Raw := codedToRaw codedTarget\nend Peanlib.CloudZModOrderSemantic')
host+='#print axioms '+ns+'.sourceProof\n'
(work/'Host.lean').write_text(host)
(work/'AddOrderBridge.lean').write_text((src/'AddOrderBridge.lean').read_text())
(work/'GraphHost.lean').write_text(Path('../peanlib-release-cloud/survey/cloud-ring-foundation-classes-exact/support/GraphHost.lean').read_text())
(work/'RawTypeAudit.lean').write_text(f'''import Mathlib.Data.ZMod.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env←getEnv
  let some (.thmInfo raw):=env.find? `{source} | throwError "actual indexed source not a theorem"
  let mut deps:Array String:=#[]
  for c in raw.type.getUsedConstants do
    for ax in ←collectAxioms c do
      unless deps.contains ax.toString do deps:=deps.push ax.toString
  IO.println (toJson deps).compress
#check @{source}
''')
(work/'FreshSemantic.lean').write_text(f'''import Host
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {{}}) : Bool :=
 match todo with
 | []=>false
 | n::rest=>if n=src then true else if seen.contains n then sourceOccurs env src rest seen else
   let next:=match env.find? n with
   | none=>[]
   | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
   sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
 let env←getEnv
 let src:=`{source}
 let eqName:=`{ns}.closedSemanticEquivalence
 let pfName:=`{ns}.sourceProof
 let target:=`{ns}.codedTarget
 let some (.thmInfo raw):=env.find? src | throwError "missing actual source"
 let some (.thmInfo eq):=env.find? eqName | throwError "missing semantic equivalence"
 let some (.thmInfo pf):=env.find? pfName | throwError "missing actual PA-linked source proof"
 let some (.thmInfo coded):=env.find? target | throwError "missing PA target"
 let .ok true:=Kernel.isDefEq env {{}} raw.type (mkConst `{ns}.Raw) | throwError "raw type mismatch"
 let .ok true:=Kernel.isDefEq env {{}} raw.type pf.type | throwError "source proof mismatch"
 let .ok _:=Kernel.check env {{}} (Expr.letE `_checked raw.type (mkConst pfName) (.bvar 0) false) | throwError "source proof typed assignment rejected"
 let equivType:=mkApp2 (mkConst ``Iff) raw.type (mkConst `{ns}.Coded)
 let .ok true:=Kernel.isDefEq env {{}} equivType eq.type | throwError "actual full equivalence type mismatch"
 let .ok _:=Kernel.check env {{}} (Expr.letE `_checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
 for root in [eqName,pfName,target,`{ns}.rawToCoded,`{ns}.codedToRaw] do
  let some decl:=env.find? root | throwError "missing witness"
  if sourceOccurs env src (decl.type.getUsedConstants.toList ++ (((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD [])) then throwError "source proof occurs transitively"
 for root in [`Replay.exportedNegative,`Replay.verified] do
  unless sourceOccurs env root coded.value.getUsedConstants.toList do throwError "actual PA target proof not reached"
  unless sourceOccurs env root pf.value.getUsedConstants.toList do throwError "actual native source proof not linked to verified PA"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 let eqDeps:=(←collectAxioms eqName).map Name.toString
 let codedDeps:=(←collectAxioms target).map Name.toString
 unless codedDeps.isEmpty do throwError "coded target has axioms"
 IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
 IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
 IO.println "actual whole original source proof typed assignment accepted; reaches both PA roots; opaque original source absent"
#print axioms {ns}.closedSemanticEquivalence
#print axioms {ns}.codedTarget
#print axioms {ns}.rawToCoded
#print axioms {ns}.codedToRaw
#print axioms {ns}.sourceProof
''')
