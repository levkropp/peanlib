// Read-only, process-local index of already recorded PA certificates.
// This is an optional shortcut for proof discovery: it never certifies a new
// Mathlib source alias, runs a fresh kernel verification, or changes a pin.
// Every returned receipt is audited from current task/proof/replay/evidence
// bytes using reportReplay; candidate metadata alone is never a cache hit.
import assert from 'node:assert/strict'
import {dirname,resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {read,json,line,sha,pin} from './environment.mjs'
import {inventory,paths,reportReplay,serialize,assertReceiptRevision} from './records.mjs'
import {pinTask,pinDraft} from './validate.mjs'
import {revision} from '../survey/catalog.mjs'

const safePath=p=>{
 assert.ok(typeof p==='string'&&p.length>0,'Missing receipt artifact path')
 const normalized=p.replaceAll('\\','/')
 assert.ok(!normalized.startsWith('/')&&!/[:\0]/.test(normalized)&&normalized.split('/').every(s=>s&&s!=='.'&&s!=='..'),'Receipt artifact must be a repository-relative path')
 return normalized
}
const digest=(s,label)=>{assert.match(s,/^[a-f0-9]{64}$/,label+' invalid SHA-256');return s}
const fromCanonical=id=>{const p=paths(id);return {taskPath:p.task,proofPath:p.proof,replayPath:p.replay,evidencePath:p.evidence}}
const fromSupplemental=c=>{
 const evidencePath=safePath(c.evidence_path),base=dirname(evidencePath).replaceAll('\\','/')
 return {evidencePath,taskPath:c.task_path??base+'/task.json',proofPath:c.proof_path??base+'/proof.json',replayPath:c.replay_path??base+'/Replay.lean'}
}
const orderedHashes=r=>[r.task,r.proof,r.replay]
const verifyReceiptIdentity=(r,label)=>{
 assertReceiptRevision(r,label)
 assert.equal(r.lean,'4.33.1',label+' Lean version mismatch')
 assert.equal(r.theory,'pa',label+' expected PA evidence')
 for(const f of ['task','proof','replay','emit'])digest(r.sha256?.[f],label+' '+f)
}

// Build the *candidate* table using small task/evidence files only. A lookup
// always audits the matched proof and complete standalone replay, even on a
// second lookup. Matching by raw task bytes (project LF text) is intentional:
// similar formulas, equivalent encodings, or a bare task hash do not suffice.
export function createReceiptIndex({canonicalIds=inventory(),ledger=json('sources/scope-evidence.json')}={}){
 assert.equal(ledger.mathlibRevision,revision,'Supplementary receipt ledger Mathlib revision mismatch')
 assert.equal(ledger.leanVersion,'4.33.1','Supplementary receipt ledger Lean version mismatch')
 assert.ok(Array.isArray(canonicalIds)&&new Set(canonicalIds).size===canonicalIds.length,'Duplicate canonical receipt ID')
 const refs=new Map(),byTask=new Map(),seenSources=new Set()
 function add(artifactPaths,claim){
  const p=Object.fromEntries(Object.entries(artifactPaths).map(([k,v])=>[k,safePath(v)]))
  const key=JSON.stringify([p.taskPath,p.proofPath,p.replayPath,p.evidencePath])
  let ref=refs.get(key)
  if(!ref){
   const taskText=read(p.taskPath),task=JSON.parse(taskText);pinTask(task)
   const taskHash=sha(taskText),evidenceText=read(p.evidencePath),metadata=JSON.parse(evidenceText)
   verifyReceiptIdentity(metadata,p.evidencePath)
   assert.equal(metadata.sha256.task,taskHash,p.taskPath+' task bytes differ from recorded receipt')
   ref={...p,taskText,taskHash,evidenceHash:sha(evidenceText),recordedHashes:metadata.sha256,claims:[]}
   refs.set(key,ref)
   const bucket=byTask.get(taskHash)??[]
   for(const other of bucket)assert.equal(other.taskText,taskText,'Conflicting exact bytes for task SHA-256')
   bucket.push(ref);byTask.set(taskHash,bucket)
  }
  if(claim.kind==='canonical')assert.equal(ref.taskText,line(JSON.parse(ref.taskText)),'Canonical pinned task must use its exact serialized line')
  else{
   assert.deepEqual(orderedHashes(claim.sha256),orderedHashes(ref.recordedHashes),claim.source+' conflicting receipt task/proof/replay hashes')
  }
  ref.claims.push(claim)
 }
 for(const id of canonicalIds)add(fromCanonical(id),{kind:'canonical',id})
 for(const entry of ledger.entries){
  if(entry.sourceKind!=='theorem'||!entry.paCertificate)continue
  const c=entry.paCertificate
  assert.ok(typeof entry.source==='string'&&entry.source.length&&!seenSources.has(entry.source),'Unknown or duplicate supplementary source')
  seenSources.add(entry.source)
  assert.equal(c.kernel,true,entry.source+' missing recorded PA kernel check')
  assert.equal(c.standalone,true,entry.source+' missing recorded standalone replay')
  add(fromSupplemental(c),{kind:'supplementary',source:entry.source,exactPreviouslyRecorded:Boolean(c.exact_import),
   sha256:{task:digest(c.task_sha256,entry.source),proof:digest(c.proof_sha256,entry.source),replay:digest(c.replay_sha256,entry.source)},
   zeroAxiomDeclarations:structuredClone(c.zero_axiom_declarations)})
 }
 function audit(ref,taskText,artifacts){
  const currentTask=read(ref.taskPath),proofText=read(ref.proofPath),replay=read(ref.replayPath),evidenceText=read(ref.evidencePath)
  assert.equal(currentTask,taskText,ref.taskPath+' exact task bytes changed')
  assert.equal(sha(evidenceText),ref.evidenceHash,ref.evidencePath+' receipt changed since candidate indexing')
  const task=JSON.parse(currentTask),proof=JSON.parse(proofText);pinDraft(task,proof)
  const recorded=JSON.parse(evidenceText);verifyReceiptIdentity(recorded,ref.evidencePath)
  const end='\nend Replay\n',pos=replay.indexOf(end);assert.ok(pos>0,ref.replayPath+' missing replay terminator')
  const fresh=reportReplay(recorded.id,currentTask,proofText,replay.slice(0,pos+end.length),replay,recorded.verification,recorded.standalone)
  assert.deepEqual(fresh,recorded,ref.evidencePath+' current proof/replay receipt mismatch')
  assert.deepEqual(fresh.sha256,ref.recordedHashes,ref.evidencePath+' indexed receipt hashes changed')
  for(const claim of ref.claims){
   if(claim.kind==='canonical'){
    assert.equal(fresh.id,claim.id,'Canonical receipt ID mismatch')
    assert.equal(currentTask,line(task),'Canonical task serialization mismatch')
    assert.equal(proofText,line(proof),'Canonical proof serialization mismatch')
    assert.equal(serialize(fresh),evidenceText,'Canonical receipt serialization mismatch')
   }else{
    assert.deepEqual(orderedHashes(fresh.sha256),orderedHashes(claim.sha256),claim.source+' supplemental receipt hash mismatch')
    assert.deepEqual(fresh.zeroAxiomDeclarations,claim.zeroAxiomDeclarations,claim.source+' supplemental replay axiom audit mismatch')
   }
  }
  return {taskPath:ref.taskPath,proofPath:ref.proofPath,replayPath:ref.replayPath,evidencePath:ref.evidencePath,
   sha256:structuredClone(fresh.sha256),peanis:fresh.peanis,lean:fresh.lean,theory:fresh.theory,
   ...(fresh.receiptSchema?{receiptSchema:fresh.receiptSchema}:{}),
   auditedReceipt:true,recordedKernel:true,recordedStandalone:true,newKernelCheck:false,exactSourceCredit:false,
   ordinaryExportPremise:fresh.ordinaryExportPremise,zeroAxiomDeclarations:[...fresh.zeroAxiomDeclarations],
   sources:ref.claims.map(claim=>claim.kind==='canonical'?{kind:claim.kind,id:claim.id}:{kind:claim.kind,source:claim.source,exactPreviouslyRecorded:claim.exactPreviouslyRecorded}),
   ...(artifacts?{artifactText:{task:currentTask,proof:proofText,replay,evidence:evidenceText}}:{})}
 }
 function lookup(task,{expectedSHA256,artifacts=false}={}){
  assert.equal(typeof artifacts,'boolean','artifacts must be a boolean')
  const taskText=typeof task==='string'?task:line(task);pinTask(JSON.parse(taskText))
  const taskSHA256=sha(taskText)
  if(expectedSHA256!==undefined)assert.equal(expectedSHA256,taskSHA256,'Claimed task hash does not match exact task bytes')
  const candidates=byTask.get(taskSHA256)
  if(!candidates)return null
  // Different valid proofs of the same pinned task are legitimate. Audit all
  // candidate receipts before returning any; fail closed on tampered/conflicting
  // evidence rather than silently selecting a different receipt.
  const matches=[...candidates].sort((a,b)=>Number(b.claims.some(c=>c.kind==='canonical'))-Number(a.claims.some(c=>c.kind==='canonical'))||a.evidencePath.localeCompare(b.evidencePath,'en'))
  const receipts=matches.map(ref=>audit(ref,taskText,artifacts))
  const proofLineageCount=new Set(receipts.map(r=>JSON.stringify([r.sha256.proof,r.sha256.replay]))).size
  // Equal task bytes do not choose among distinct validated proofs. Only
  // identical proof/replay lineages have an unambiguous preferred path.
  return {taskSHA256,proofLineageCount,ambiguousProofLineage:proofLineageCount>1,
   preferredEvidencePath:proofLineageCount===1?receipts[0].evidencePath:null,receipts}
 }
 return {stats:{distinctTasks:byTask.size,receiptReferences:refs.size,canonicalReceipts:canonicalIds.length,supplementarySourceRecords:seenSources.size},lookup}
}

if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const [file]=process.argv.slice(2);assert.ok(file&&process.argv.length===3,'Usage: node tools/receipt-index.mjs PINNED_TASK_JSON')
 // CLI accepts a repository-relative task file to keep proof paths explicit.
 const index=createReceiptIndex(),result=index.lookup(read(safePath(file)))
 console.log(JSON.stringify({stats:index.stats,result},null,2))
}
