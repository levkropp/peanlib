// Run after actual fresh stock gates. Does not edit any canonical evidence.
// Required logs: exact fresh reports named after the fresh .lean file with .audit.txt,
// semantic validation.log is actual stdout of FreshSemantic.lean.
import fs from 'node:fs'
import path from 'node:path'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
import {normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs'
const read=p=>fs.readFileSync(p,'utf8')
const json=p=>JSON.parse(read(p))
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const write=(p,s)=>fs.writeFileSync(p,s)
const dump=(p,v)=>write(p,JSON.stringify(v,null,2)+'\n')
const file=p=>({path:p,sha256:sha(p)})
const dep=p=>({...file(p),axioms:[]})
const revision='0df444a360eaa60ab8c11dca51a86af692955474'
const prior='survey/checked-quadratic-criterion-cohort/evidence/'
const landmark='survey/quadratic-reciprocity-landmark/evidence/'
const square='survey/quadratic-reciprocity-square-exact/evidence/'
const two='survey/quadratic-reciprocity-two-exact/evidence/'
const negtwo='survey/quadratic-reciprocity-neg-two-exact/evidence/'
const sem=landmark+'components/terminal/'
const coreNative=['GraphHost','FactorView','PowerView','ZModBridge','ZModExtBridge','QuadraticHost'].map(x=>prior+x+'.lean')
const comp=(base,form,ns,extras=[])=>{
 const indexPath=base+'component-index.json',index=json(indexPath),term=index.terminal
 const formal=base+form+'.lean',report=base+form+'.log'
 for(const leaf of ['fullTargetExact','fullDerivation','fullPA','exportedNegative'])
  assert.ok(read(report).includes("'"+ns+"."+leaf+"' does not depend on any axioms"),'Actual formal zero-axiom audit missing '+leaf)
 const support=[prior+'QuadraticFormalLinks.lean',...extras]
 return {
  index,term,support,
  fields:{component_index_path:indexPath,component_index_sha256:sha(indexPath),
   composedArithmeticStatement:JSON.stringify(term.dischargedFormula),
   formal_derivation_file:formal,formal_derivation_sha256:sha(formal),
   formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',
   formal_derivation_report_path:report,formal_derivation_report_sha256:sha(report),
   formal_support_files:support.map(file)}
 }
}
const unique=xs=>[...new Set(xs)]
const entries=[]
function buildExact(base,form,ns,exact,targets,extras){
 if(!fs.existsSync(base+form+'.lean'))return
 const c=comp(base,form,ns,extras)
 const bridgeFile=base+exact+'.lean',comparison=read(bridgeFile)
 const proofNs=ns.replace(/Links$/,'Exact')
 for(const [leaf,gate] of targets){
  const fresh=base+gate+'.lean',report=base+gate+'.audit.txt'
  if(!fs.existsSync(report)){console.log('Awaiting actual fresh stock report '+report);continue}
  const log=read(report),first=log.indexOf('\n'),raw=JSON.parse(log.slice(0,first)),theorem=proofNs+'.'+leaf
  assert.ok(raw.length&&new Set(raw).size===raw.length)
  assert.equal(log,JSON.stringify(raw)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
  const normalized=normalizedTypeForDeclaration(comparison,theorem),t=c.term
  const receipt={...Object.fromEntries(['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations'].map(k=>[k,t[k]])),kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridgeFile,comparison_sha256:sha(bridgeFile),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),fresh_import_report_path:report,fresh_import_report_sha256:sha(report),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:normalized},...c.fields}
  const bridges=unique([c.index.euler_criterion.linked_path,...coreNative,prior+'QuadraticFormalLinks.lean',...Object.values(c.index).map(x=>x.linked_path),...extras,base+form+'.lean',landmark+'QRNative.lean'])
  // QRNative uses the full QR formal module, even in the two-supplement case,
  // though only square conversion helpers are traversed.
  const nativeDeps=unique([...bridges,landmark+'QREisensteinLinked.lean',landmark+'QRFloorClosedLinked.lean',landmark+'QRTerminalLinked.lean',landmark+'QRFormalLinks.lean'])
  entries.push({source:'ZMod.'+leaf,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:normalized,encodingRoute:'checked-stock-v3-composed-quadratic-reciprocity',arithmeticStatement:JSON.stringify(t.conditionalFormula),bridge:theorem,bridgeFile,bridgeSHA256:sha(bridgeFile),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:nativeDeps.map(dep),paCertificate:receipt})
 }
}
buildExact(square,'QRSquareFormalLinks','Peanlib.QRSquareLinks','QRSquareExact',[
 ['exists_sq_eq_prime_iff_of_mod_four_eq_one','QRSquareFreshOne'],['exists_sq_eq_prime_iff_of_mod_four_eq_three','QRSquareFreshThree']
],[landmark+'QRFormalLinks.lean'])
buildExact(two,'QRTwoFormalLinks','Peanlib.QRTwoLinks','QRTwoExact',[['exists_sq_eq_two_iff','QRTwoFresh']],[])
buildExact(negtwo,'QRNegTwoFormalLinks','Peanlib.QRNegTwoLinks','QRNegTwoExact',[['exists_sq_eq_neg_two_iff','QRNegTwoFresh']],[])
dump('.work/qr-exact-fragment.json',{schemaVersion:1,mathlibRevision:revision,leanVersion:'4.33.1',entries})
console.log(entries.length,'exact candidate entries after actual fresh report check')
const v=sem+'validation.log'
if(fs.existsSync(v)){
 const log=read(v),rows=log.split('\n').filter(x=>x.startsWith('[[')).map(JSON.parse)
 const names=['Peanlib.QRLegendre.closedSemanticEquivalence','Peanlib.QRLegendre.rawToCoded','Peanlib.QRLegendre.codedToRaw']
 const coded='Peanlib.QRLegendre.codedProof'
 assert.ok(log.includes('@legendreSym.quadratic_reciprocity :')&&log.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'))
 assert.ok(log.includes("'"+coded+"' does not depend on any axioms"))
 assert.equal(rows.length,1,'Unique actual fresh dependency row required')
 const [raw,[bridge,zero]]=rows[0];assert.deepEqual(zero,[])
 for(const n of names)assert.ok(log.includes("'"+n+"' depends on axioms: ["))
 const c=comp(landmark,'QRFormalLinks','Peanlib.QRLinks'),t=c.term,e=json(t.evidence_path)
 const files=Object.fromEntries(['Replay.lean','task.json','proof.json','evidence.json','FreshSemantic.lean','RawTypeAudit.lean','README.md','validation.log'].map(x=>[x,sha(sem+x)]))
 const m={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source:'legendreSym.quadratic_reciprocity',sourceModule:'Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity',mathlibRevision:revision,leanVersion:'4.33.1',paTaskId:e.id,paSha256:e.sha256,paZeroAxiomDeclarations:e.zeroAxiomDeclarations,paWholeFormula:t.conditionalFormula,composedArithmeticStatement:t.dischargedFormula,formalCompositionEvidencePath:c.fields.formal_derivation_file,formalCompositionEvidenceSha256:c.fields.formal_derivation_sha256,formalPA:c.fields.formal_derivation,formalNegativeExport:c.fields.formal_negative_export,formalCompositionAuditPath:c.fields.formal_derivation_report_path,formalCompositionAuditSha256:c.fields.formal_derivation_report_sha256,formalSupportFiles:c.fields.formal_support_files,componentIndexPath:c.fields.component_index_path,componentIndexSha256:c.fields.component_index_sha256,rawTypeExactKernelChecked:true,freshTypedAssignmentAccepted:true,sourceProofOccursTransitively:false,codedTargetAxioms:[],rawTypeAxioms:raw,semanticEquivalenceAxioms:bridge,semanticEquivalence:names[0],codedTargetProjection:coded,rawToCoded:names[1],codedToRaw:names[2],validationLogPath:'validation.log',validationLogSha256:sha(v),file_sha256:files}
 m.composedCertificate={...Object.fromEntries(['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations'].map(k=>[k,t[k]])),kernel:true,standalone:true,...c.fields}
 m.semanticBridgeFiles=[...coreNative,prior+'QuadraticUnitHost.lean','survey/quadratic-legendre-semantic/LegendreGateway.lean',landmark+'QRNative.lean',landmark+'QRLegendreSemantic.lean'].map(file)
 dump(sem+'semantic-evidence.json',m)
 dump('.work/qr-semantic-entry.json',file(sem+'semantic-evidence.json'))
 console.log('Semantic manifest built, separate zero-credit entry. Run current official semantic validator.')
}else console.log('Awaiting actual FreshSemantic stock validation.log.')
