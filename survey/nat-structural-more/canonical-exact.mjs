
import {read,here,run,json} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {proposition} from './canonical-bridge.mjs'
import {writeFileSync,existsSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/nat-struct7'),plans=JSON.parse(read('.work/nat-struct7/plans.json')),idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH,tick=String.fromCharCode(96)
const srcs=new Map();for(const {path,decls}of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const results=[]
for(const [j,p] of plans.entries()){
 if(j%jobs!==idx)continue
 const dir=join(base,'evidence',p.id),env={...stock,LEAN_PATH:dir+delimiter+mathlib}
 if(!existsSync(join(dir,'GraphBridge.olean')))continue
 try{
  const probe='import GraphBridge\nimport '+srcs.get(p.name)+'\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+p.name+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+'Peanlib.Structural.original | throwError "proof missing"\n  unless clean.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA negative export absent"\n  let deps ← collectAxioms '+tick+'Peanlib.Structural.original\n  unless deps.isEmpty do throwError "graph comparison not axiom-free"\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "not kernel definitionally equal"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n  IO.println ((toJson rawDeps).compress)\n'
  writeFileSync(join(dir,'ProbeExact.lean'),probe)
  const deps=JSON.parse(run('lean',['ProbeExact.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,mode=norm?'Normalized':'Raw',mod='Exact'+mode,chk='Check'+mode,theorem='Peanlib.StructuralExact.exact',checked='Peanlib.StructuralExact.checked'
  const [normalizedType]=proposition(p.ast)
  let bridge='import GraphBridge\nimport '+srcs.get(p.name)+'\n'
  if(norm)bridge+='theorem '+theorem+' : '+normalizedType+' := Peanlib.Structural.original\n'
  else bridge+='open Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+p.name+' | throwError "raw missing"\n  addDecl (.thmDecl { name := '+tick+theorem+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+'Peanlib.Structural.original })\n'
  bridge+='#print axioms '+theorem+'\n'
  writeFileSync(join(dir,mod+'.lean'),bridge)
  const exact=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env})
  if(exact!=="'"+theorem+"' does not depend on any axioms\n")throw Error(exact)
  let fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+p.name+'\n  let proof := '+tick+theorem+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo graph) := env.find? '+tick+'Peanlib.Structural.original | throwError "graph proof missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains '+tick+'Peanlib.Structural.original do throwError "graph export missing"\n  unless graph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n  let proofDeps ← collectAxioms proof\n  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'
  if(norm)fresh+='  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+theorem+'\n'
  else fresh+='  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let checkedDeps ← collectAxioms '+tick+checked+'\n  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"\n#print axioms '+theorem+'\n#print axioms '+checked+'\n'
  writeFileSync(join(dir,chk+'.lean'),fresh)
  const audit=run('lean',[chk+'.lean'],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+theorem+"' does not depend on any axioms\n":"'"+theorem+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n"
  if(audit!==expected)throw Error('unexpected exact audit: '+audit)
  writeFileSync(join(dir,'ExactImport.log'),audit)
  const rec=JSON.parse(read('.work/nat-struct7/evidence/'+p.id+'/evidence.json'))
  results.push({source:p.name,id:p.id,theorem,checked:norm?theorem:checked,arithmeticStatement:p.ast,normalized:norm,normalizedType:norm?normalizedType:null,sourceTypeAxioms:deps,freshCheckKind:norm?'kernel_defeq_typed_let':'raw_source_declaration',bridgePath:p.id+'/'+mod+'.lean',freshPath:p.id+'/'+chk+'.lean',reportPath:p.id+'/ExactImport.log',evidence:rec.sha256})
  writeFileSync(join(base,'canonical-results-'+idx+'.json'),JSON.stringify(results,null,2)+'\n')
  console.log('CANONICAL VERIFIED',p.name,mode,deps)
 }catch(e){console.log('CANONICAL MISS',p.name,e.message.slice(-1200))}
}

