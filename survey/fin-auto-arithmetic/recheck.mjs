
import {read,here,run,json} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {writeFileSync,readdirSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/fin-gcd6'),rows=readdirSync(base).filter(f=>/^results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/fin-gcd6/'+f))),plans=new Map(JSON.parse(read('.work/fin-gcd6/plans.json')).map(r=>[r.name,r]))
const srcs=new Map();for(const {path,decls}of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH,tick=String.fromCharCode(96),out=[]
for(const [j,r]of rows.entries()){
 if(j%jobs!==idx)continue
 const dir=join(base,'evidence',r.id),env={...stock,LEAN_PATH:dir+delimiter+mathlib},p=plans.get(r.source)
 const norm=r.sourceTypeAxioms.length>0,mode=norm?'Normalized':'Raw',mod='FinExact'+mode,chk='CheckFinExact'+mode,theorem='Peanlib.FinGcd'+mode+'.exact_0',freshName='Peanlib.FinGcd'+mode+'.checked_0'
 try{
  if(!norm){
   const bridge='import GraphSupport\nimport Arithmetic\nimport '+srcs.get(r.source)+'\nnamespace Peanlib.FinGcdRaw\nset_option maxHeartbeats 8000000\ntheorem exact_0 : type_of% @'+r.source+' := by\n'+(p.binders.length?'  intro '+p.binders.join(' ')+'\n':'')+'  have certificate := Replay.arithmetic '+p.args.join(' ')+'\n  exact '+p.host+'\nend Peanlib.FinGcdRaw\n#print axioms '+theorem+'\n'
   writeFileSync(join(dir,mod+'.lean'),bridge)
  }
  const exact=run('lean',['--root=.','-o',mod+'.olean',mod+'.lean'],{cwd:dir,env})
  if(exact!=="'"+theorem+"' does not depend on any axioms\n")throw Error(exact)
  const common='import '+mod+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let source := '+tick+r.source+'\n  let proof := '+tick+theorem+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains '+tick+'Replay.arithmetic do throwError "PA export missing"\n  let proofDeps ← collectAxioms proof\n  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n'
  let fresh=common
  if(norm)fresh+='  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected type conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+theorem+'\n'
  else fresh+='  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"\n  addDecl (.thmDecl {name := '+tick+freshName+', levelParams := raw.levelParams, type := raw.type, value := mkConst proof})\n  let checkedDeps ← collectAxioms '+tick+freshName+'\n  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"\n#print axioms '+theorem+'\n#print axioms '+freshName+'\n'
  writeFileSync(join(dir,chk+'.lean'),fresh)
  const report=run('lean',[chk+'.lean'],{cwd:dir,env}),expected=norm?JSON.stringify(r.sourceTypeAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n":"'"+theorem+"' does not depend on any axioms\n'"+freshName+"' does not depend on any axioms\n"
  if(report!==expected)throw Error('unexpected complete fresh audit: '+report)
  writeFileSync(join(dir,'ExactImport'+mode+'.log'),report)
  out.push({...r,theorem,checked:norm?theorem:freshName,bridgePath:r.id+'/'+mod+'.lean',freshPath:r.id+'/'+chk+'.lean',reportPath:r.id+'/ExactImport'+mode+'.log',normalized:norm,normalizedType:norm?r.normalizedType:null,freshCheckKind:norm?'kernel_defeq_typed_let':'raw_source_declaration'})
  writeFileSync(join(base,'corrected-results-'+idx+'.json'),JSON.stringify(out,null,2)+'\n')
  console.log('CORRECTED',r.source,mode,r.sourceTypeAxioms)
 }catch(e){console.log('CORRECTION FAILED',r.source,e.message.slice(-900))}
}

