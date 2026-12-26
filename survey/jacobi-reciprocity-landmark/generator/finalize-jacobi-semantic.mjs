// Run in root after genuine fresh stock audit; no claim if report missing or fails.
import fs from 'node:fs'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
const base='survey/jacobi-reciprocity-landmark/evidence/'
const leaf=base+'components/terminal/'
const prev='survey/checked-quadratic-criterion-cohort/evidence/'
const qr='survey/quadratic-reciprocity-landmark/evidence/'
const read=p=>fs.readFileSync(p,'utf8')
const json=p=>JSON.parse(read(p))
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const file=p=>({path:p,sha256:sha(p)})
const indexPath=base+'component-index.json',index=json(indexPath),t=index.terminal,e=json(t.evidence_path)
assert.equal(t.evidence_path,leaf+'evidence.json')
for(const k of ['task','proof','replay'])assert.equal(t[k+'_sha256'],e.sha256[k])
const formal=base+'JacobiFormalLinks.lean',formalLog=base+'JacobiFormalLinks.log',ns='Peanlib.JacobiLinks'
for(const n of ['primeListDerivation','fullTargetExact','fullDerivation','fullPA','exportedNegative'])assert.ok(read(formalLog).includes("'"+ns+'.'+n+"' does not depend on any axioms"))
const validation=leaf+'validation.log',log=read(validation)
assert.ok(log.includes('@jacobiSym.quadratic_reciprocity :')&&log.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'))
const rows=log.split('\n').filter(s=>s.startsWith('[[')).map(s=>JSON.parse(s))
assert.equal(rows.length,1)
const [raw,[bridge,coded]]=rows[0];assert.deepEqual(coded,[])
const codedProof='Peanlib.JacobiNative.codedProof'
assert.ok(log.includes("'"+codedProof+"' does not depend on any axioms"))
const semanticNS='Peanlib.JacobiSemantic'
for(const n of ['closedSemanticEquivalence','rawToCoded','codedToRaw'])assert.match(log,new RegExp("'"+semanticNS+"\\."+n+"' depends on axioms: \\["))
const support=[prev+'QuadraticFormalLinks.lean',qr+'QRFormalLinks.lean'].map(file)
const c={...Object.fromEntries(['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations'].map(k=>[k,t[k]])),kernel:true,standalone:true,
 component_index_path:indexPath,component_index_sha256:sha(indexPath),composedArithmeticStatement:JSON.stringify(t.dischargedFormula),formal_derivation_file:formal,formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:formalLog,formal_derivation_report_sha256:sha(formalLog),formal_support_files:support}
const native=['LegacyBlockSupport','JacobiFactorProductLinked','JacobiFactorPrimeLinked','JacobiNativeFactors','JacobiNativeGraphs','JacobiNative','JacobiSemantic'].flatMap(n=>[base+n+'.lean',base+n+'.log']).filter(p=>fs.existsSync(p)).map(file)
const legacyHelper={kind:'stock-core-v1',coreSha256:'b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e',path:base+'LegacyBlockSupport.lean',sha256:sha(base+'LegacyBlockSupport.lean'),pinned_source_path:base+'LegacyBlockPinned.lean.txt',pinned_source_sha256:sha(base+'LegacyBlockPinned.lean.txt'),audit_report_path:base+'LegacyBlockSupport.log',audit_report_sha256:sha(base+'LegacyBlockSupport.log')}
assert.equal(legacyHelper.pinned_source_sha256,'03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21')
const aux=[['survey/finite-data/primefactors-product/scope_primefactors_product/','JacobiFactorProductLinked'],['survey/finite-data/primefactors-prime/scope_primefactors_prime_member_prime/','JacobiFactorPrimeLinked']].map(([d,n])=>{
 const receipt=json(d+'evidence.json')
 return {evidence_path:d+'evidence.json',evidence_sha256:sha(d+'evidence.json'),task_path:d+'task.json',task_sha256:sha(d+'task.json'),proof_path:d+'proof.json',proof_sha256:sha(d+'proof.json'),replay_path:d+'Replay.lean',replay_sha256:sha(d+'Replay.lean'),checkerRevision:receipt.peanis,linked_module:n,sharedPreludeSha256:'515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19',legacyHelper,linked_path:base+n+'.lean',linked_sha256:sha(base+n+'.lean'),linked_report_path:base+n+'.log',linked_report_sha256:sha(base+n+'.log'),zero_axiom_declarations:receipt.zeroAxiomDeclarations}
})
const files=Object.fromEntries(['Replay.lean','task.json','proof.json','evidence.json','FreshSemantic.lean','RawTypeAudit.lean','README.md','validation.log'].map(x=>[x,sha(leaf+x)]))
const rec={tier:'semantic_equivalence_only',countsTowardExactCoverage:false,source:'jacobiSym.quadratic_reciprocity',sourceModule:'Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol',mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',paTaskId:e.id,paSha256:e.sha256,paZeroAxiomDeclarations:e.zeroAxiomDeclarations,paWholeFormula:t.conditionalFormula,composedArithmeticStatement:t.dischargedFormula,formalCompositionEvidencePath:formal,formalCompositionEvidenceSha256:sha(formal),formalPA:ns+'.fullDerivation',formalNegativeExport:ns+'.exportedNegative',formalCompositionAuditPath:formalLog,formalCompositionAuditSha256:sha(formalLog),formalSupportFiles:support,componentIndexPath:indexPath,componentIndexSha256:sha(indexPath),composedCertificate:c,semanticSupportFiles:native,semanticAuxiliaryReceipts:aux,
 rawTypeExactKernelChecked:true,freshTypedAssignmentAccepted:true,sourceProofOccursTransitively:false,codedTargetAxioms:[],rawTypeAxioms:raw,semanticEquivalenceAxioms:bridge,semanticEquivalence:semanticNS+'.closedSemanticEquivalence',codedTargetProjection:codedProof,rawToCoded:semanticNS+'.rawToCoded',codedToRaw:semanticNS+'.codedToRaw',validationLogPath:'validation.log',validationLogSha256:sha(validation),file_sha256:files}
const priorNative=['GraphHost','FactorView','PowerView','ZModBridge','ZModExtBridge','QuadraticHost','QuadraticUnitHost'].map(n=>prev+n+'.lean').concat(['survey/quadratic-legendre-semantic/LegendreGateway.lean',qr+'QRNative.lean',qr+'QRLegendreSemantic.lean'])
rec.semanticBridgeFiles=[...native.filter(x=>x.path.endsWith('.lean')),...priorNative.map(file)]
fs.writeFileSync(leaf+'semantic-evidence.json',JSON.stringify(rec,null,2)+'\n')
fs.writeFileSync('.work/jacobi-semantic-entry.json',JSON.stringify(file(leaf+'semantic-evidence.json'),null,2)+'\n')
console.log('Prepared actual Jacobi whole-source semantic record. No exact coverage credit; run official semantic validator.')
