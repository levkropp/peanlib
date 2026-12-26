import {readFileSync,writeFileSync,copyFileSync,mkdirSync,existsSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import assert from 'node:assert/strict'
import {sha,run,pretty,read,here,json} from '../tools/environment.mjs'
import {expectedLog} from '../tools/records.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import {supplementalCoverage} from '../tools/scope-coverage.mjs'
import {validateSupplementalAppend} from './supplemental-append-audit.mjs'
import {planTypeProbe,observedProbeLog,parseObservedDeps} from './type-probe-plan.mjs'

// A common immutable stock PA receipt and compiled producer, with separate
// raw and normalized fresh import groups. Every entry gets its own source
// theorem check, actual type dependency list and zero-axiom theorem report.
export async function groupedPositiveCohort({stage,taskId,cohort,host,cases,description,sharedReceipt}){
 const root=here(),out=here('survey','finite-data',cohort),dest=join(out,'receipt'),batch=join(resolve(stage),'batch-group')
 mkdirSync(dest,{recursive:true});mkdirSync(batch,{recursive:true})
 const paDest=here('survey','finite-data','filter-ext','scope_ico_bag_inter')
 const selected=cases.filter(([key])=>process.argv.length<4||process.argv.slice(3).includes(key));assert.ok(selected.length)
 const proofOf=key=>'Peanlib.ScopeListSum.scopeExact_'+key,proofs=selected.map(([key])=>proofOf(key))
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,taskId,f)))copyFileSync(join(stage,taskId,f),join(batch,f))
 const baseComparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,body])=>'theorem scopeExact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofs.map(p=>'#print axioms '+p+'\n').join('')
 const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=environment(checkout(),false),env={...mathlib,LEAN_PATH:batch+delimiter+mathlib.LEAN_PATH}
 const lean=(args,e)=>run('lean',args,{cwd:batch,env:e})
 // Recompile the current immutable source with current stock Lean, never trust a pre-existing cache.
 lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
 assert.equal(lean(['--root=.','-o','Arithmetic.olean','Arithmetic.lean'],{...stock,LEAN_PATH:batch}),expectedLog(JSON.parse(readFileSync(join(paDest,'arithmetic.json'),'utf8')).zeroAxiomDeclarations))
 const head='import GroupedPort\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nset_option linter.unusedVariables false\n'+`partial def peanlibSourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then peanlibSourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      peanlibSourceOccurs env src (next++rest) (seen.insert n)
`
 function auditedSourceRef(source){
  const parts=source.split('.'), i=parts.findIndex(p=>/^\d+$/.test(p))
  if(i<0)return {expression:'`'+source,guard:''}
  let expression='`'+parts.slice(0,i).join('.')
  for(const segment of parts.slice(i)) expression=/^\d+$/.test(segment)?'(Name.num '+expression+' '+segment+')':'(Name.str '+expression+' '+JSON.stringify(segment)+')'
  return {expression,guard:'  unless source.toString == '+JSON.stringify(source)+' do throwError "actual numeric source name mismatch"\n'}
 }
 function auditBlock([key,source,type,body],mode,deps){const proof=proofOf(key),ref=auditedSourceRef(source);return `run_cmd liftTermElabM do
  let env ← getEnv
  let source := ${ref.expression}
${ref.guard}  let proof := \`${proof}
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains \`Replay.arithmetic do throwError "positive PA arithmetic export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
`+(mode==='probe'?'':`  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #[${deps.map(x=>JSON.stringify(x)).join(',')}] do throwError "actual source dependency mismatch"
`)+(mode==='raw'?`  let checked := \`Peanlib.ScopeListSum.freshRaw_${key}
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
`:mode==='normalized'?`  let assignment := Expr.letE \`checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
`:'')+`  IO.println (toJson rawDeps).compress
#print axioms ${proof}
`}
 // Optional inline classification only for new/uncredited sources.
 // Existing comparison hashes remain exactly reproducible in legacy mode.
 const requested=process.env.PEANLIB_INLINE_TYPE_PROBE==='1'
 const existingTypeSources=requested?new Set([...json('sources/scope-evidence.json').entries.map(e=>e.source),...json('sources/comparisons.json').declarations.map(e=>e.name)]):new Set()
 const plan=planTypeProbe({requested,host,sources:selected.map(c=>c[1]),existing:existingTypeSources,baseComparison,head,
   probeBlocks:selected.map(c=>auditBlock(c,'probe',[])).join('\n')})
 const comparison=plan.comparison
 writeFileSync(join(batch,'GroupedPort.lean'),comparison)
 const ordinaryPortLog=expectedLog(proofs)
 const portLog=lean(['--root=.','-o','GroupedPort.olean','GroupedPort.lean'],env)
 let separateProbeLog
 if(!plan.inline){
  assert.equal(portLog,ordinaryPortLog)
  writeFileSync(join(batch,'TypeProbe.lean'),plan.probe)
  separateProbeLog=lean(['TypeProbe.lean'],env)
 }
 const probeLog=observedProbeLog(plan,portLog,ordinaryPortLog,separateProbeLog)
 if(plan.inline)writeFileSync(join(batch,'TypeProbe.inline.log'),probeLog)
 // Classification does not confer exact credit. The following actual raw
 // and normalized fresh imports, type/axiom checks and opaque-inclusive
 // proof-source exclusion remain unchanged and mandatory.
 const observed=parseObservedDeps(probeLog,proofs,expectedLog)
 const deps=new Map(selected.map((c,i)=>[c[0],observed[i]]))
 const freshMeta=new Map()
 for(const mode of ['raw','normalized']){
  const group=selected.filter(c=>(deps.get(c[0]).length?'normalized':'raw')===mode);if(!group.length)continue
  const name=mode==='raw'?'GroupedFreshRaw.lean':'GroupedFreshNormalized.lean'
  const fresh=head+group.map(c=>auditBlock(c,mode,deps.get(c[0]))).join('\n');writeFileSync(join(batch,name),fresh)
  const actual=lean([name],env),expected=group.map(c=>JSON.stringify(deps.get(c[0]))+'\n'+expectedLog([proofOf(c[0])])).join('');assert.equal(actual,expected)
  copyFileSync(join(batch,name),join(dest,name));writeFileSync(join(dest,name+'.log'),actual)
  const actualLines=actual.trimEnd().split('\n');assert.equal(actualLines.length,2*group.length)
  for(const [i,c] of group.entries()){const key=c[0],proof=proofOf(key),report=actualLines.slice(2*i,2*i+2).join('\n')+'\n';assert.equal(report,JSON.stringify(deps.get(key))+'\n'+expectedLog([proof]));const reportName='ExactImport-'+key+'.log';if(mode==='normalized')writeFileSync(join(dest,reportName),report);freshMeta.set(key,{mode,name,reportName,fresh,report})}
 }
 copyFileSync(join(batch,'GroupedPort.lean'),join(dest,'GroupedPort.lean'))
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])if(existsSync(join(batch,f))){
  if(sharedReceipt){assert.ok(existsSync(join(paDest,f)),sharedReceipt+' immutable PA artifact missing: '+f);assert.deepEqual(readFileSync(join(paDest,f)),readFileSync(join(batch,f)),sharedReceipt+' immutable PA artifact differs: '+f)}
  else copyFileSync(join(batch,f),join(paDest,f))
 }
 const rec=JSON.parse(readFileSync(join(paDest,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/'),paRel=f=>relative(root,join(paDest,f)).replaceAll('\\','/'),catalogue=loadCatalog()
 const entries=selected.map(([key,source,type])=>{
  const proof=proofOf(key),rawDeps=deps.get(key),meta=freshMeta.get(key),normalized=meta.mode==='normalized'
  const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===source&&z[2]==='t'));assert.equal(matches.length,1,source)
  const exactImport={theorem:proof,comparison_path:rel('GroupedPort.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel(meta.name),fresh_import_sha256:sha(meta.fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,source_type_axioms:rawDeps,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration'}
  const entry={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:rawDeps,encodingRoute:'finite-data-'+cohort,arithmeticStatement:description,bridge:proof,bridgeFile:rel('GroupedPort.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:paRel('Replay.lean'),sha256:rec.sha256.replay,axioms:[]},{path:paRel('Arithmetic.lean'),sha256:sha(read(paRel('Arithmetic.lean'))),axioms:[]}],paCertificate:{evidence_path:paRel('evidence.json'),task_path:paRel('task.json'),proof_path:paRel('proof.json'),replay_path:paRel('Replay.lean'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
  if(normalized){entry.normalizedType=type;Object.assign(exactImport,{normalized_type:type,fresh_import_report_path:rel(meta.reportName),fresh_import_report_sha256:sha(meta.report)})}
  console.log(source+' exact grouped; source dependencies '+JSON.stringify(rawDeps));return entry
 })
 const oldLedger=json('sources/scope-evidence.json');const upgraded=new Set(entries.map(e=>e.source));const old=oldLedger.entries.filter(e=>upgraded.has(e.source));for(const e of old){assert.equal(e.paCertificate.task_sha256,rec.sha256.task);assert.ok(!e.paCertificate.exact_import,'Refusing to replace existing exact proof')}; const ledger={...oldLedger,entries:oldLedger.entries.filter(e=>!upgraded.has(e.source))}
 // Worker-only optional disjoint append audit. Full existing ledger is
 // always verified; every additional artifact enters the same coverage
 // validator. Independent full merged release validation is unchanged.
 const {fresh}=validateSupplementalAppend({catalog:catalogue,ledger,entries,coverage:supplementalCoverage,
   incremental:process.env.PEANLIB_INCREMENTAL_APPEND_AUDIT==='1'})
 writeFileSync(join(out,'evidence-fragment.json'),pretty({schemaVersion:ledger.schemaVersion,mathlibRevision:ledger.mathlibRevision,leanVersion:ledger.leanVersion,entries}))
 console.log(`${entries.length} exact shared receipt sources passed (${fresh.length} new)`)
}
