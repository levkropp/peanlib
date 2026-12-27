import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {readArtifactBytes} from './environment.mjs'
import {dirname} from 'node:path'
import {here,json,read,sha} from './environment.mjs'
import {assertReceiptRevision,reportReplay,expectedLog} from './records.mjs'
import {revision} from '../survey/catalog.mjs'

const schema='peanlib-semantic-evidence-v1'
const hostAxioms=new Set(['propext','Quot.sound','Classical.choice'])
const shaBytes=p=>createHash('sha256').update(readArtifactBytes(p)).digest('hex')
const hash=(path,expected)=>{assert.match(expected,/^[0-9a-f]{64}$/);assert.equal(shaBytes(path),expected,'Semantic artifact hash differs: '+path)}
const safeLeaf=s=>typeof s==='string'&&/^[A-Za-z0-9][A-Za-z0-9_.-]*$/.test(s)&&s!=='.'&&s!=='..'
const depSet=(xs,label)=>{
 assert.ok(Array.isArray(xs)&&new Set(xs).size===xs.length&&xs.every(x=>hostAxioms.has(x)),label+' has unknown or duplicate host axioms')
 return [...xs].sort()
}
// The proof search must include theorem/opaque values. Lean's default
// ConstantInfo.value? skips opaque bodies, so a direct name check is not
// adequate for a claimed transitive source-proof exclusion.
export function validateOpaqueTraversal(sourceAudit){
 assert.match(sourceAudit,/value\?\s*(?:true\b|\(\s*allowOpaque\s*:=\s*true\s*\))/u,
  'Semantic source-proof exclusion must traverse opaque theorem bodies')
 assert.ok(!/value\?\s*\.map\b/u.test(sourceAudit),'Semantic source-proof exclusion uses default opaque-skipping value?')
}
function axiomLog(log,name){
 assert.match(name,/^[A-Za-z0-9_'.]+$/)
 const prefix="'"+name+"' ",singles=log.split('\n').filter(x=>x.startsWith(prefix))
 assert.ok(singles.length,'Missing axiom audit for '+name)
 const sets=singles.map(x=>{
  const tail=x.slice(prefix.length)
  if(tail==='does not depend on any axioms')return []
  const match=tail.match(/^depends on axioms: \[(.*)\]$/)
  assert.ok(match,'Malformed axiom line '+name)
  return depSet(match[1].trim()?match[1].split(',').map(v=>v.trim()):[],name)
 })
 for(const d of sets)assert.deepEqual(d,sets[0],name+' inconsistent axiom audit')
 return sets[0]
}
import {validateComposedCertificate,classifyStockPrelude} from './composed-certificate.mjs'
// A semantic-only source may be backed by a checked composed PA proof even
// when the same PA formula has no exact Mathlib source type. Never require or
// fabricate an exact ledger row for that case. The entire formal DAG, exact
// target, audited proof and terminal receipt are still independently bound.
export function validateSemanticComposition(m,receipt){
 const fields=['componentIndexPath','componentIndexSha256','formalCompositionEvidencePath','formalCompositionEvidenceSha256','formalPA','composedArithmeticStatement']
 const hasFormal=fields.some(k=>Object.hasOwn(m,k))
 if(Object.hasOwn(m,'composedCertificate')){
  assert.ok(hasFormal&&fields.every(k=>Object.hasOwn(m,k)),'Standalone semantic composition missing formal metadata')
  const c=m.composedCertificate
  assert.ok(c&&typeof c==='object'&&!Array.isArray(c)&&c.kernel===true&&c.standalone===true,'Invalid standalone semantic composed certificate')
  for(const [key,field] of [['component_index_path','componentIndexPath'],['component_index_sha256','componentIndexSha256'],['formal_derivation_file','formalCompositionEvidencePath'],['formal_derivation_sha256','formalCompositionEvidenceSha256'],['formal_derivation','formalPA']]){
   assert.equal(c[key],m[field],'Standalone semantic formal metadata mismatch: '+key)
  }
  const r=validateComposedCertificate(c)
  assert.ok(r,'Missing unconditional standalone semantic PA derivation')
  assert.equal(c.evidence_path,r.index.terminal.evidence_path,'Standalone semantic terminal evidence path mismatch')
  assert.deepEqual(r.target,m.composedArithmeticStatement,'Semantic full composed target mismatch')
  assert.deepEqual([receipt.sha256.task,receipt.sha256.proof,receipt.sha256.replay],[c.task_sha256,c.proof_sha256,c.replay_sha256],'Semantic terminal receipt mismatch')
  return r
 }
 if(hasFormal){
  const matches=json('sources/scope-evidence.json').entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import&&e.paCertificate.component_index_path===m.componentIndexPath&&e.paCertificate.component_index_sha256===m.componentIndexSha256&&e.paCertificate.formal_derivation_file===m.formalCompositionEvidencePath&&e.paCertificate.formal_derivation_sha256===m.formalCompositionEvidenceSha256&&e.paCertificate.formal_derivation===m.formalPA)
  assert.ok(matches.length,'Missing exact linked formal PA composition for semantic source')
  const c=matches[0].paCertificate,r=validateComposedCertificate(c)
  assert.ok(r,'Missing unconditional semantic PA derivation')
  assert.deepEqual(r.target,m.composedArithmeticStatement,'Semantic full composed target mismatch')
  assert.deepEqual([receipt.sha256.task,receipt.sha256.proof,receipt.sha256.replay],[c.task_sha256,c.proof_sha256,c.replay_sha256],'Semantic terminal receipt mismatch')
  return r
 }
 return null
}
// Standalone composed semantic evidence also pins the actual native bridge
// and its local helper sources, rather than relying on unversioned imports.
export function validateSemanticBridgeFiles(m,sourceAudit){
 if(!Object.hasOwn(m,'composedCertificate')&&!Object.hasOwn(m,'semanticBridgeFiles'))return
 const files=m.semanticBridgeFiles
 assert.ok(Array.isArray(files)&&files.length>0,'Missing semantic bridge source files')
 const seen=new Set(),modules=new Set()
 for(const x of files){
  assert.ok(x&&typeof x.path==='string'&&x.path.startsWith('survey/')&&x.path.endsWith('.lean')&&x.path.split('/').every(safeLeaf),'Unsafe semantic bridge source path')
  assert.ok(!seen.has(x.path),'Duplicate semantic bridge source');seen.add(x.path)
  hash(x.path,x.sha256);modules.add(x.path.split('/').at(-1).slice(0,-5))
 }
 const imports=[...sourceAudit.matchAll(/^import ([A-Za-z_][A-Za-z0-9_.]*)/gm)].map(x=>x[1]).filter(n=>!n.startsWith('Lean')&&!n.startsWith('Mathlib'))
 for(const name of imports)assert.ok(modules.has(name),'Missing native semantic import '+name)
}
// Some native interpretations use previously certified arithmetic witnesses
// in addition to the closed PA target. Bind those exact existing PA receipts,
// their actual linked namespace copies and the fixed official legacy helper.
const safeSurveyPath=p=>typeof p==='string'&&p.startsWith('survey/')&&p.split('/').every(safeLeaf)
function linkedHash(path,sha256){
 assert.ok(safeSurveyPath(path),'Unsafe semantic support artifact path')
 hash(path,sha256);return read(path)
}
export function validateSemanticAuxiliaryReceipts(m,composition,sourceAudit){
 if(Object.hasOwn(m,'semanticSupportFiles')){
  assert.ok(Array.isArray(m.semanticSupportFiles),'Invalid semantic support list')
  const set=new Set()
  for(const f of m.semanticSupportFiles){assert.ok(f&&!set.has(f.path)&&/\.(?:lean|log|txt)$/.test(f.path),'Duplicate or invalid semantic support artifact');set.add(f.path);linkedHash(f.path,f.sha256)}
 }
 if(!Object.hasOwn(m,'semanticAuxiliaryReceipts'))return
 const aux=m.semanticAuxiliaryReceipts
 assert.ok(composition&&Array.isArray(aux)&&aux.length>0,'Missing semantic auxiliary composition')
 const anchor=composition.index[composition.anchor],anchorText=read(anchor.replay_path),anchorOff=anchorText.indexOf('namespace Replay')
 assert.ok(anchorOff>0,'Missing semantic anchor prelude')
 const anchorClass=classifyStockPrelude(anchorText.slice(0,anchorOff))
 assert.equal(anchorClass.kind,'checked','Semantic auxiliary anchor must be official checked-stock')
 const names=new Set(),ledger=json('sources/scope-evidence.json')
 const legacyNames=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
 for(const a of aux){
  assert.ok(a&&typeof a.linked_module==='string'&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(a.linked_module)&&!names.has(a.linked_module),'Invalid or repeated semantic auxiliary module')
  names.add(a.linked_module)
  const evidence=JSON.parse(linkedHash(a.evidence_path,a.evidence_sha256)),task=linkedHash(a.task_path,a.task_sha256),proof=linkedHash(a.proof_path,a.proof_sha256),replay=linkedHash(a.replay_path,a.replay_sha256)
  assertReceiptRevision(evidence,'Semantic auxiliary PA receipt')
  assert.equal(evidence.theory,'pa');assert.equal(evidence.peanis,a.checkerRevision)
  assert.deepEqual([a.task_sha256,a.proof_sha256,a.replay_sha256],[evidence.sha256.task,evidence.sha256.proof,evidence.sha256.replay],'Semantic auxiliary receipt lineage mismatch')
  assert.deepEqual(a.zero_axiom_declarations,evidence.zeroAxiomDeclarations)
  const end='\nend Replay\n',pos=replay.indexOf(end)
  assert.ok(pos>0,'Missing auxiliary standalone Replay terminator')
  assert.deepEqual(reportReplay(evidence.id,task,proof,evidence.receiptSchema?replay:replay.slice(0,pos+end.length),replay,evidence.verification,evidence.standalone),evidence)
  assert.ok(ledger.entries.some(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import&&e.paCertificate.evidence_path===a.evidence_path&&e.paCertificate.task_sha256===a.task_sha256&&e.paCertificate.proof_sha256===a.proof_sha256&&e.paCertificate.replay_sha256===a.replay_sha256),'No existing exact-ledger auxiliary receipt')
  const off=replay.indexOf('namespace Replay')
  assert.ok(off>0,'Missing auxiliary PA prelude')
  const ownClass=classifyStockPrelude(replay.slice(0,off))
  assert.equal(ownClass.preludeSha256,a.sharedPreludeSha256)
  assert.equal(ownClass.kind,'legacy-block','Only exact official legacy-block auxiliary compatibility supported')
  assert.equal(ownClass.core,anchorClass.core,'Changed auxiliary PA core')
  const h=a.legacyHelper
  assert.ok(h&&h.kind==='stock-core-v1','Missing official auxiliary legacy helper')
  assert.equal(h.coreSha256,sha(anchorClass.core))
  assert.equal(h.pinned_source_sha256,'03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21','Unknown auxiliary official helper source')
  const official=linkedHash(h.pinned_source_path,h.pinned_source_sha256)
  assert.ok(official.startsWith('import Peanis.Kernel\n'));assert.equal(ownClass.tail.trim(),official.slice('import Peanis.Kernel\n'.length).trim(),'Auxiliary helper tail differs from official pinned source')
  assert.equal(linkedHash(h.path,h.sha256),'import Replay\n\n'+ownClass.tail+legacyNames.map(n=>'#print axioms '+n).join('\n')+'\n','Changed auxiliary legacy helper module')
  assert.equal(linkedHash(h.audit_report_path,h.audit_report_sha256),expectedLog(legacyNames),'Auxiliary helper zero audit mismatch')
  assert.ok(a.linked_path.endsWith('/'+a.linked_module+'.lean'),'Auxiliary linked module name mismatch')
  assert.equal(linkedHash(a.linked_path,a.linked_sha256),'import Replay\nimport LegacyBlockSupport\n\n'+replay.slice(off).replace(/\bReplay\b/g,a.linked_module),'Auxiliary linked module differs from canonical replay body')
  assert.equal(linkedHash(a.linked_report_path,a.linked_report_sha256),expectedLog(a.zero_axiom_declarations.map(n=>n.replace(/^Replay\./,a.linked_module+'.'))),'Auxiliary linked zero audit mismatch')
  assert.ok(sourceAudit.includes(a.linked_module+'.exportedNegative')&&sourceAudit.includes(a.linked_module+'.verified'),'Fresh semantic provenance check omits actual auxiliary export/verification '+a.linked_module)
 }
}
// Checked-stock native auxiliary receipts are independently bound to
// canonical task/proof/replay bytes, not just a list of host file hashes.
export function validateCheckedSemanticAuxiliaryReceipts(m,composition,sourceAudit){
 if(!Object.hasOwn(m,'checkedSemanticAuxiliaryReceipts'))return
 const aux=m.checkedSemanticAuxiliaryReceipts
 assert.ok(composition&&Array.isArray(aux)&&aux.length>0,'Missing checked semantic auxiliary composition')
 const anchor=composition.index[composition.anchor],anchorText=read(anchor.replay_path),anchorOff=anchorText.indexOf('namespace Replay')
 assert.ok(anchorOff>0,'Missing checked semantic anchor prelude')
 const anchorClass=classifyStockPrelude(anchorText.slice(0,anchorOff))
 assert.equal(anchorClass.kind,'checked','Checked semantic auxiliary anchor must be official checked-stock')
 const names=new Set((m.semanticAuxiliaryReceipts??[]).map(a=>a.linked_module))
 for(const a of aux){
  assert.ok(a&&typeof a.linked_module==='string'&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(a.linked_module)&&!names.has(a.linked_module),'Invalid or repeated checked semantic auxiliary module')
  names.add(a.linked_module)
  const evidence=JSON.parse(linkedHash(a.evidence_path,a.evidence_sha256)),task=linkedHash(a.task_path,a.task_sha256),proof=linkedHash(a.proof_path,a.proof_sha256),replay=linkedHash(a.replay_path,a.replay_sha256)
  assertReceiptRevision(evidence,'Checked semantic auxiliary PA receipt')
  assert.equal(a.receiptSchema,'peanis/checked-pa/v1');assert.equal(evidence.receiptSchema,a.receiptSchema)
  assert.equal(evidence.theory,'pa');assert.equal(evidence.peanis,a.checkerRevision)
  assert.equal(a.producerCommand,'verify-emit-checked');assert.equal(evidence.verification.producerCommand,a.producerCommand)
  assert.deepEqual([a.task_sha256,a.proof_sha256,a.replay_sha256],[evidence.sha256.task,evidence.sha256.proof,evidence.sha256.replay],'Checked auxiliary receipt lineage mismatch')
  assert.deepEqual(a.zero_axiom_declarations,evidence.zeroAxiomDeclarations)
  assert.deepEqual(reportReplay(evidence.id,task,proof,replay,replay,evidence.verification,evidence.standalone),evidence)
  const off=replay.indexOf('namespace Replay');assert.ok(off>0,'Missing checked auxiliary PA prelude')
  const ownClass=classifyStockPrelude(replay.slice(0,off))
  assert.equal(ownClass.kind,'checked')
  assert.equal(ownClass.preludeSha256,a.sharedPreludeSha256)
  assert.equal(ownClass.preludeSha256,anchorClass.preludeSha256,'Changed checked auxiliary stock prelude')
  assert.equal(ownClass.core,anchorClass.core,'Changed checked auxiliary PA core')
  assert.ok(a.linked_path.endsWith('/'+a.linked_module+'.lean'),'Checked auxiliary linked module name mismatch')
  assert.equal(linkedHash(a.linked_path,a.linked_sha256),'import Replay\n\n'+replay.slice(off).replace(/\bReplay\b/g,a.linked_module),'Checked auxiliary linked module differs from canonical replay body')
  assert.equal(linkedHash(a.linked_report_path,a.linked_report_sha256),evidence.standalone.replace(/\bReplay\./g,a.linked_module+'.'),'Checked auxiliary linked zero audit mismatch')
  assert.ok(sourceAudit.includes(a.linked_module+'.exportedNegative')&&sourceAudit.includes(a.linked_module+'.verified'),'Fresh semantic provenance check omits actual checked auxiliary export/verification '+a.linked_module)
 }
}
export function validateSemanticRecord(catalog,row){
 assert.ok(/^survey\/(?:[A-Za-z0-9_-]+\/)+semantic-evidence\.json$/.test(row.path),'Invalid semantic record path')
 hash(row.path,row.sha256)
 const d=dirname(row.path).replaceAll('\\','/')+'/',m=json(row.path)
 assert.equal(m.tier,'semantic_equivalence_only')
 assert.equal(m.countsTowardExactCoverage,false)
 assert.equal(m.mathlibRevision,revision);assert.equal(m.leanVersion,'4.33.1')
 assert.equal(m.rawTypeExactKernelChecked,true);assert.equal(m.freshTypedAssignmentAccepted,true)
 assert.equal(m.sourceProofOccursTransitively,false)
 assert.deepEqual(m.codedTargetAxioms,[])
 const rawDeps=depSet(m.rawTypeAxioms,'Raw source type'),equivDeps=depSet(m.semanticEquivalenceAxioms,'Semantic bridge')
 assert.ok(m.sourceModule.startsWith('Mathlib.'),'Unknown original source module')
 const file=catalog.files.get(m.sourceModule.slice('Mathlib.'.length).replaceAll('.','/'))
 assert.ok(file,'Unknown semantic source module')
 const candidates=file.decls.filter(x=>x[0]===m.source&&x[2]==='t')
 assert.equal(candidates.length,1,'Unknown or ambiguous original theorem slot')
 assert.ok(m.file_sha256&&typeof m.file_sha256==='object'&&!Array.isArray(m.file_sha256))
 const required=['task.json','proof.json','Replay.lean','evidence.json','README.md','FreshSemantic.lean','RawTypeAudit.lean']
 for(const f of required)assert.ok(Object.hasOwn(m.file_sha256,f),'Missing semantic proof artifact '+f)
 for(const [f,h] of Object.entries(m.file_sha256)){assert.ok(safeLeaf(f)&&!/[.](?:olean|ilean|exe|dll|so|o|zip|pdb|obj|bundle)$/iu.test(f),'Invalid or compiled semantic artifact path');hash(d+f,h)}
 assert.ok(safeLeaf(m.validationLogPath),'Invalid semantic validation log path')
 hash(d+m.validationLogPath,m.validationLogSha256)
 const task=read(d+'task.json'),proof=read(d+'proof.json'),src=read(d+'Replay.lean'),receipt=json(d+'evidence.json')
 assertReceiptRevision(receipt,'Semantic PA receipt')
 assert.equal(receipt.id,m.paTaskId);assert.equal(receipt.theory,'pa')
 assert.deepEqual(JSON.parse(task),['pa',m.paWholeFormula,'?'])
 assert.deepEqual(receipt.sha256,m.paSha256);assert.deepEqual(receipt.zeroAxiomDeclarations,m.paZeroAxiomDeclarations)
 const end='\nend Replay\n',pos=src.indexOf(end)
 assert.ok(pos>0,'Missing standalone Replay terminator')
 const raw=receipt.receiptSchema?src:src.slice(0,pos+end.length)
 assert.deepEqual(reportReplay(receipt.id,task,proof,raw,src,receipt.verification,receipt.standalone),receipt)
 const composition=validateSemanticComposition(m,receipt)
 const log=read(d+m.validationLogPath)
 assert.ok(log.split('\n').some(x=>x.startsWith('@'+m.source+' :')||x.startsWith(m.source+' :')),'No separately audited original source type')
 const sourceAudit=read(d+'FreshSemantic.lean')
 validateSemanticBridgeFiles(m,sourceAudit)
 validateSemanticAuxiliaryReceipts(m,composition,sourceAudit)
 validateCheckedSemanticAuxiliaryReceipts(m,composition,sourceAudit)
 assert.ok(sourceAudit.includes('Kernel.isDefEq')&&sourceAudit.includes('Kernel.check')&&sourceAudit.includes('sourceOccurs'),'Missing whole source equivalence kernel check')
 validateOpaqueTraversal(sourceAudit)
 assert.ok(log.includes('fresh raw-to-coded typed assignment accepted; source theorem absent transitively'),'No audited fresh typed assignment and source-proof exclusion')
 assert.deepEqual(axiomLog(log,m.semanticEquivalence),equivDeps)
 assert.deepEqual(axiomLog(log,m.codedTargetProjection),[])
 const rawToCoded=axiomLog(log,m.rawToCoded),codedToRaw=axiomLog(log,m.codedToRaw)
 assert.deepEqual([...new Set([...rawToCoded,...codedToRaw])].sort(),equivDeps)
 const dependencyRows=log.split('\n').filter(x=>x.startsWith('[[')).map(x=>{try{return JSON.parse(x)}catch{return null}}).filter(x=>Array.isArray(x)&&x.length===2&&Array.isArray(x[0])&&Array.isArray(x[1])&&x[1].length===2)
 assert.ok(dependencyRows.some(x=>JSON.stringify(depSet(x[0],'Fresh raw dependencies'))===JSON.stringify(rawDeps)&&JSON.stringify(depSet(x[1][0],'Fresh bridge dependencies'))===JSON.stringify(equivDeps)&&Array.isArray(x[1][1])&&x[1][1].length===0),'Fresh raw/bridge/coded dependency audit disagrees')
 return {name:m.source,path:file.path,line:candidates[0][1],recordPath:row.path,readmePath:d+'README.md',taskPath:d+'task.json',proofPath:d+'proof.json',replayPath:d+'Replay.lean',evidencePath:d+'evidence.json',freshLogPath:d+m.validationLogPath,rawTypeAxioms:m.rawTypeAxioms,semanticEquivalenceAxioms:m.semanticEquivalenceAxioms,codedTarget:m.codedTargetProjection,equivalence:m.semanticEquivalence,checkerRevision:receipt.peanis,taskSHA256:sha(task),countsTowardExactCoverage:false}
}
export function semanticCoverage(catalog,exactNames=new Set(),manifest=json('sources/semantic-evidence.json')){
 assert.equal(manifest.schema,schema);assert.equal(manifest.mathlibRevision,revision);assert.equal(manifest.leanVersion,'4.33.1')
 assert.ok(Array.isArray(manifest.entries))
 const records=manifest.entries.map(r=>validateSemanticRecord(catalog,r)),names=new Set(records.map(r=>r.name))
 assert.equal(names.size,records.length,'Duplicate semantic source slot')
 return records.filter(r=>!exactNames.has(r.name)).sort((a,b)=>a.name.localeCompare(b.name))
}
