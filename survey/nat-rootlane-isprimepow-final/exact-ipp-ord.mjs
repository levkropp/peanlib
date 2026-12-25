
import {read,here,run,sha} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {proposition} from './canonical-ipp-ord-bridge.mjs'
import {writeFileSync,existsSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/nat-roots13'),plans=JSON.parse(read('.work/nat-roots13/plans-ipp-ord.json')),idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH,tick=String.fromCharCode(96)
const srcs=new Map();for(const {path,decls}of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const resultPath=join(base,"ipp-ord-canonical-results-"+idx+".json"),results=existsSync(resultPath)?JSON.parse(read(".work/nat-roots13/ipp-ord-canonical-results-"+idx+".json")):[]
for(const [j,p]of plans.entries()){
 if(j%jobs!==idx||results.some(r=>r.source===p.name))continue
 const dir=join(base,'evidence',p.id),env={...stock,LEAN_PATH:dir+delimiter+mathlib}
 if(!existsSync(join(dir,'GraphBridge.olean')))continue
 try{
  const probe='import GraphBridge\nimport '+srcs.get(p.name)+'\nimport Lean.Util.CollectAxioms\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+p.name+' | throwError "raw missing"\n  let some (.thmInfo clean) := env.find? '+tick+'Peanlib.Structural.original | throwError "proof missing"\n  unless clean.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA negative export absent"\n  let deps ← collectAxioms '+tick+'Peanlib.Structural.original\n  unless deps.isEmpty do throwError "graph comparison not axiom-free"\n  let same := match Kernel.isDefEq env {} raw.type clean.type with | .ok true => true | _ => false\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n  IO.println ((toJson (same,rawDeps)).compress)\n'
  writeFileSync(join(dir,'ProbeExtraExact.lean'),probe)
  const [same,deps]=JSON.parse(run('lean',['ProbeExtraExact.lean'],{cwd:dir,env}).trim()),norm=deps.length>0,mode=norm?'Normalized':'Raw',suffix=plans.filter(q=>q.id===p.id).length>1?'_'+sha(p.name).slice(0,8):'',mod='ExtraExact'+mode+suffix,chk='ExtraCheck'+mode+suffix,report='ExtraExactImport'+suffix+'.log',theorem='Peanlib.StructuralExtra.exact',checked='Peanlib.StructuralExtra.checked',view='Peanlib.StructuralExtra.view'
  const [canonicalType]=proposition(p.ast),normalizedType=same?canonicalType:p.normalizedType
  if(!normalizedType)throw Error('no clean source signature')
  let bridge='import GraphBridge\nimport '+srcs.get(p.name)+'\nopen Peanlib.Compare\n'
  const hasFactor=JSON.stringify(p.ast).includes('"factorization"'),hasCount=JSON.stringify(p.ast).includes('"primeCounting'),countRewrites=[JSON.stringify(p.ast).includes('"primeCountingBelow"')?'Peanlib.PrimeCountingView.countBelowEq':null,JSON.stringify(p.ast).includes('"primeCounting"')?'Peanlib.PrimeCountingView.countLEEq':null].filter(Boolean)
  const hasIPP=JSON.stringify(p.ast).includes('"primePow"')
  if(JSON.stringify(p.ast).includes('"prime"')||hasFactor||hasCount||hasIPP)bridge+=read('survey/PrimeView.lean.inc')+'\n'
  if(hasFactor||hasCount){const v=read('.work/nat-valuation10/FactorView.lean');bridge+=v.slice(v.indexOf('namespace Peanlib.FactorizationView'),v.indexOf('def rawScalar'))+'\nend Peanlib.FactorizationView\n'}
  if(hasIPP)bridge+=read('.work/nat-roots13/IsPrimePowView.lean.inc')+'\n'
  if(hasCount)bridge+=read('.work/nat-roots13/PrimeCountingView.lean.inc')+'\n'
  let proofBody=' := by\n'+(p.binders.length?'  intro '+p.binders.join(' ')+'\n':'')+(hasFactor?'  simp only [Peanlib.FactorizationView.scalarFactorEq] at *\n':'')+(hasCount?'  simp only ['+countRewrites.join(',')+'] at *\n':'')+'  have certificate := Peanlib.Structural.original '+p.args.join(' ')+'\n  exact '+p.host+'\n'
  if(p.name==='IsPrimePow.exists_ordCompl_eq_one')proofBody=` := by\n  intro n h\n  have certificate := Peanlib.Structural.original n ((Peanlib.MathlibView.boundedPrimePowIff n).mpr h)\n  obtain ⟨p,hp,he⟩ := certificate\n  refine ⟨p,(Peanlib.MathlibView.primeIff p).mp hp,?_⟩\n  rw [Peanlib.FactorizationView.scalarFactorEq]\n  exact he\n`
  if(p.name==='exists_ordCompl_eq_one_iff_isPrimePow')proofBody=` := by\n  intro n h\n  have certificate := Peanlib.Structural.original n h\n  constructor\n  · intro hp\n    obtain ⟨p,hp,he⟩ := certificate.mp ((Peanlib.MathlibView.boundedPrimePowIff n).mpr hp)\n    refine ⟨p,(Peanlib.MathlibView.primeIff p).mp hp,?_⟩\n    rw [Peanlib.FactorizationView.scalarFactorEq]\n    exact he\n  · rintro ⟨p,hp,he⟩\n    apply (Peanlib.MathlibView.boundedPrimePowIff n).mp\n    apply certificate.mpr\n    refine ⟨p,(Peanlib.MathlibView.primeIff p).mpr hp,?_⟩\n    rw [Peanlib.FactorizationView.scalarFactorEq] at he\n    exact he\n`
  if(norm)bridge+='namespace Peanlib.StructuralExtra\ntheorem exact : '+normalizedType+(same?' := Peanlib.Structural.original\n':proofBody)+'end Peanlib.StructuralExtra\n'
  else {
   if(!same)bridge+='theorem '+view+' : '+normalizedType+proofBody
   bridge+='open Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let some (.thmInfo raw) := env.find? '+tick+p.name+' | throwError "raw missing"\n  addDecl (.thmDecl {name := '+tick+theorem+', levelParams := raw.levelParams, type := raw.type, value := mkConst '+tick+(same?'Peanlib.Structural.original':view)+'})\n'
  }
  bridge+=(!same&&!norm?'#print axioms '+view+'\n':'')+'#print axioms '+theorem+'\n'
  writeFileSync(join(dir,mod+'.lean'),bridge)
  const exact=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env})
  const expectedExact=(!same&&!norm?"'"+view+"' does not depend on any axioms\n":"")+"'"+theorem+"' does not depend on any axioms\n"
  if(exact!==expectedExact)throw Error(exact)
  let fresh='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+p.name+'\n  let proof := '+tick+theorem+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  let some (.thmInfo graph) := env.find? '+tick+'Peanlib.Structural.original | throwError "graph proof missing"\n  unless graph.value.getUsedConstants.contains '+tick+'Replay.exportedNegative do throwError "PA export missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n'
  if(!same&&!norm)fresh+='  unless clean.value.getUsedConstants.contains '+tick+view+' do throwError "normalized PA-derived view missing"\n  let some (.thmInfo v) := env.find? '+tick+view+' | throwError "view missing"\n  if v.value.getUsedConstants.contains source then throwError "source theorem used in view proof"\n  unless v.value.getUsedConstants.contains '+tick+'Peanlib.Structural.original do throwError "graph export missing"\n'
  else fresh+='  unless clean.value.getUsedConstants.contains '+tick+'Peanlib.Structural.original do throwError "graph export missing"\n'
  fresh+='  let proofDeps ← collectAxioms proof\n  unless proofDeps.isEmpty do throwError "saved theorem has axioms"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'
  if(norm)fresh+='  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+theorem+'\n'
  else fresh+='  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"\n  addDecl (.thmDecl {name := '+tick+checked+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let checkedDeps ← collectAxioms '+tick+checked+'\n  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"\n#print axioms '+theorem+'\n#print axioms '+checked+'\n'
  writeFileSync(join(dir,chk+'.lean'),fresh)
  const audit=run('lean',[chk+'.lean'],{cwd:dir,env}),expected=norm?JSON.stringify(deps)+'\n'+"'"+theorem+"' does not depend on any axioms\n":"'"+theorem+"' does not depend on any axioms\n'"+checked+"' does not depend on any axioms\n"
  if(audit!==expected)throw Error('unexpected actual fresh audit: '+audit)
  writeFileSync(join(dir,report),audit)
  const rec=JSON.parse(read('.work/nat-roots13/evidence/'+p.id+'/evidence.json'))
  results.push({source:p.name,id:p.id,theorem,checked:norm?theorem:checked,arithmeticStatement:p.ast,normalized:norm,normalizedType:norm?normalizedType:null,sourceTypeAxioms:deps,freshCheckKind:norm?'kernel_defeq_typed_let':'raw_source_declaration',bridgePath:p.id+'/'+mod+'.lean',freshPath:p.id+'/'+chk+'.lean',reportPath:p.id+'/'+report,evidence:rec.sha256})
  writeFileSync(join(base,'ipp-ord-canonical-results-'+idx+'.json'),JSON.stringify(results,null,2)+'\n')
  console.log('EXTRA VERIFIED',p.name,mode,deps)
 }catch(e){console.log('EXTRA MISS',p.name,e.message.slice(-1000))}
}







