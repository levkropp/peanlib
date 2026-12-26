// Run from Peanlib root after unpacking actual stock reports.
// Two distinct whole-source semantic names, one canonical arithmetic proof lineage.
import fs from 'node:fs'
import path from 'node:path'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
const base='survey/jacobi-signed-mul-semantic/evidence/'
const leg='survey/legendre-signed-laws-semantic/evidence/'
const prior='survey/checked-quadratic-criterion-cohort/evidence/'
const qr='survey/quadratic-reciprocity-landmark/evidence/'
const jacobi='survey/jacobi-reciprocity-landmark/evidence/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p))
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const file=p=>({path:p,sha256:sha(p)})
const write=(p,s)=>fs.writeFileSync(p,s)
const dump=(p,x)=>write(p,JSON.stringify(x,null,2)+'\n')
const ix=base+'component-index.json',original=json(ix)
for(const d of Object.values(original)){
 assert.equal(sha(d.replay_path),d.replay_sha256)
 const src=read(d.replay_path),off=src.indexOf('namespace Replay')
 if(d.linked_path!==d.replay_path){
  const bytes='import Replay\n\n'+src.slice(off).replace(/\bReplay\b/g,path.basename(d.linked_path,'.lean'))
  assert.equal(read(d.linked_path),bytes,'Linked artifact changed from audited canonical source '+d.linked_path)
 }
 d.linked_sha256=sha(d.linked_path)
}
dump(ix,original)
const formal=base+'JacobiSignedFormal.lean',formalLog=base+'JacobiSignedFormal.log',ns='Peanlib.JacobiSignedLinks'
for(const n of ['fullTargetExact','fullDerivation','fullPA','exportedNegative'])
 assert.ok(read(formalLog).includes("'"+ns+'.'+n+"' does not depend on any axioms"))
const support=[prior+'QuadraticFormalLinks.lean',leg+'LegendreSignedFormal.lean'].map(file)
const semSupport=[base+'JacobiSignedNative.lean',base+'JacobiSignedNative.log',base+'JacobiSignedSemantic.lean',base+'JacobiSignedSemantic.log',leg+'LegendreSignedNative.lean',leg+'LegendreSignedNative.log',jacobi+'JacobiNative.lean',jacobi+'JacobiNativeGraphs.lean',qr+'QRLegendreSemantic.lean','survey/quadratic-legendre-semantic/LegendreGateway.lean'].map(file)
const semanticBridgeFiles=[...new Map([...json(leg+'components/terminal/semantic-evidence.json').semanticBridgeFiles,...semSupport.filter(x=>x.path.endsWith('.lean')),file(formal),file(base+'JacobiSignedLinked.lean')].map(x=>[x.path,x])).values()]
const entries=[]
for(const [mode,source] of [['Mul','jacobiSym.mul_left']]){
 const lower=mode.toLowerCase(),leaf=base+'components/terminal'+(mode==='Mul'?'':'-zero')+'/'
 const index=JSON.parse(JSON.stringify(original)),indexPath=mode==='Mul'?ix:base+'component-index-zero.json'
 const t=index.terminal
 if(mode==='Zero'){
  fs.mkdirSync(leaf,{recursive:true})
  for(const [key,name] of [['evidence_path','evidence.json'],['task_path','task.json'],['proof_path','proof.json'],['replay_path','Replay.lean']]){
   fs.copyFileSync(t[key],leaf+name);t[key]=leaf+name
  }
  dump(indexPath,index)
 }
 const receipt=json(t.evidence_path)
 assert.equal(t.evidence_path,leaf+'evidence.json')
 for(const k of ['task','proof','replay'])assert.equal(t[k+'_sha256'],receipt.sha256[k])
 fs.copyFileSync(base+'JacobiSignedFresh.lean',leaf+'FreshSemantic.lean')
 fs.copyFileSync(base+'RawTypeAudit.lean',leaf+'RawTypeAudit.lean')
 write(leaf+'validation.log',read(base+'RawTypeAudit.log')+read(base+'JacobiSignedFresh.log'))
 write(leaf+'README.md',`# Signed Jacobi multiplication

The ten-component unconditional PA derivation, using positive-negative natural pair representations of arbitrary integers and the previously checked complete Legendre multiplication law (including prime 2), proves multiplication over a beta-coded arbitrary finite prime array. The stock-zero computational target includes all natural denominators, including zero and one. The original nominal symbol is linked separately via whole-type semantic equivalence. No exact coverage credit.
`)
 const log=read(leaf+'validation.log'),rows=log.split('\n').filter(s=>s.startsWith('[[')).map(s=>JSON.parse(s))
 assert.equal(rows.length,1); const [raw,[eqdeps,zero]]=rows[0];assert.deepEqual(zero,[])
 assert.ok(log.includes('@'+source+' :')&&log.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'))
 const coded='Peanlib.JacobiSignedNative.codedProof',eqv='Peanlib.JacobiSignedSemantic.closedSemanticEquivalence'
 assert.ok(log.includes("'"+coded+"' does not depend on any axioms"))
 assert.ok(log.includes("'"+eqv+"' depends on axioms: ["))
 const certificate={...Object.fromEntries(['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations'].map(k=>[k,t[k]])),kernel:true,standalone:true,component_index_path:indexPath,component_index_sha256:sha(indexPath),composedArithmeticStatement:JSON.stringify(t.dischargedFormula),formal_derivation_file:formal,formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:formalLog,formal_derivation_report_sha256:sha(formalLog),formal_support_files:support}
 const files=Object.fromEntries(['Replay.lean','task.json','proof.json','evidence.json','FreshSemantic.lean','RawTypeAudit.lean','README.md','validation.log'].map(x=>[x,sha(leaf+x)]))
 const rec={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source,sourceModule:'Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol',mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',paTaskId:receipt.id,paSha256:receipt.sha256,paZeroAxiomDeclarations:receipt.zeroAxiomDeclarations,paWholeFormula:t.conditionalFormula,composedArithmeticStatement:t.dischargedFormula,formalCompositionEvidencePath:formal,formalCompositionEvidenceSha256:sha(formal),formalPA:ns+'.fullDerivation',formalNegativeExport:ns+'.exportedNegative',formalCompositionAuditPath:formalLog,formalCompositionAuditSha256:sha(formalLog),formalSupportFiles:support,componentIndexPath:indexPath,componentIndexSha256:sha(indexPath),composedCertificate:certificate,semanticSupportFiles:semSupport,semanticBridgeFiles,semanticAuxiliaryReceipts:json(jacobi+'components/terminal/semantic-evidence.json').semanticAuxiliaryReceipts,rawTypeExactKernelChecked:true,freshTypedAssignmentAccepted:true,sourceProofOccursTransitively:false,codedTargetAxioms:[],rawTypeAxioms:raw,semanticEquivalenceAxioms:eqdeps,semanticEquivalence:eqv,codedTargetProjection:coded,rawToCoded:'Peanlib.JacobiSignedSemantic.rawToCoded',codedToRaw:'Peanlib.JacobiSignedSemantic.codedToRaw',validationLogPath:'validation.log',validationLogSha256:sha(leaf+'validation.log'),file_sha256:files}
 dump(leaf+'semantic-evidence.json',rec)
 entries.push(file(leaf+'semantic-evidence.json'))
}
dump('.work/jacobi-signed-mul-semantic-entries.json',entries)
console.log('Validated actual source log-backed standalone composed semantic record; no exact credit.')
