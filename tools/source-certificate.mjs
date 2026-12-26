import assert from 'node:assert/strict'
import {mkdirSync,writeFileSync} from 'node:fs'
import {resolve,join,dirname} from 'node:path'
import {json,read,sha,pretty,pin} from './environment.mjs'
import {loadCatalog,sourceLink,revision} from '../survey/catalog.mjs'
import {inventory,lookup} from './progress.mjs'
import {supplementalCoverage} from './scope-coverage.mjs'
import {createReceiptIndex} from './receipt-index.mjs'
import {prover} from './prover.mjs'
import {validateComposedCertificate,composedMetadata} from './composed-certificate.mjs'

// Select an exact Mathlib source name, never a formula guess or arbitrary
// artifact path. Supplementary selection audits this actual unique source,
// its current explicit receipt paths, and recorded exact comparison evidence
// using the same policy as global coverage. Canonical selection retains the
// existing audited comparison path. This does not run a new source import
// or promote a supplementary certificate to the canonical lemma library.
export function loadSourceCertificate(name){
 assert.ok(typeof name==='string'&&name.length>0,'Expected an exact Mathlib source name')
 const ledger=json('sources/scope-evidence.json')
 const canonical=json('sources/comparisons.json').declarations.find(r=>r.name===name)
 let hit,sourceMatch,idx,sourcePath,sourceLine,composition
 if(canonical){
  const current=inventory(),r=lookup(current,name)
  assert.ok(r?.state==='verified'&&r.id===canonical.id,'Canonical source comparison is not verified')
  const exact=current.compared.get(name)
  sourcePath=r.path;sourceLine=r.line
  sourceMatch={kind:'canonical',theorem:exact.exactName,recordedKernelConversion:true,recordedFreshImport:true,
   normalized:exact.normalized,sourceTypeAxioms:r.mathlibTypeAxioms,savedTheoremAxioms:exact.axioms,additionalPremises:exact.premises,
   comparisonRecordPath:'sources/comparisons.json',comparisonRecordSHA256:sha(read('sources/comparisons.json')),declaration:exact}
  idx=createReceiptIndex({canonicalIds:[exact.id],ledger:{...ledger,entries:[]}})
  hit=idx.lookup(read(r.files.task),{expectedSHA256:r.sha256,artifacts:true})
 }else{
  const records=ledger.entries.filter(e=>e.source===name&&e.sourceKind==='theorem'&&e.paCertificate)
  assert.equal(records.length,1,'No unique verified exact supplementary source comparison for '+name)
  const entry=records[0],c=entry.paCertificate
  composition=validateComposedCertificate(c)
  assert.ok(c.exact_import,'Source has a PA receipt but no recorded exact Mathlib type match: '+name)
  const selected={...ledger,entries:[entry]},catalog=loadCatalog()
  const audited=supplementalCoverage(catalog,new Map(),new Map(),selected)
  assert.equal(audited.exact.length,1,'Supplementary source comparison is not verified')
  const r=audited.exact[0],e=r.exact
  assert.equal(r.name,name)
  sourcePath=r.path;sourceLine=r.line
  sourceMatch={kind:'supplementary',theorem:e.theorem,recordedKernelConversion:true,recordedFreshImport:true,
   normalized:e.normalized===true,sourceTypeAxioms:entry.mathlibTypeAxioms??e.source_type_axioms??null,
   savedTheoremAxioms:e.axioms,additionalPremises:e.additional_premises,
   evidence:e,bridgeDependencies:entry.bridgeDependencies??[],supportingPACertificates:c.supporting_pa_certificates??[]}
  idx=createReceiptIndex({canonicalIds:[],ledger:selected})
  hit=idx.lookup(read(r.taskPath),{expectedSHA256:r.task,artifacts:true})
  assert.equal(hit?.preferredEvidencePath,r.evidencePath,'Source receipt lineage does not match its recorded exact artifact')
 }
 assert.ok(hit&&!hit.ambiguousProofLineage&&hit.receipts.length===1,'Exact source receipt is missing or ambiguous')
 const {artifactText,...receipt}=hit.receipts[0]
 assert.ok(artifactText,'Missing audited source certificate bytes')
 const metadata={ok:true,theory:'pa',peanis:receipt.peanis,lean:'4.33.1',mathlibRevision:revision,
  name,path:sourcePath,line:sourceLine,sourceURL:sourceLink(sourcePath,sourceLine),
  state:'verified',canonicalLibraryId:canonical?.id??null,supplemental:!canonical,
  portablePACertificate:true,canonicalLibraryMembership:Boolean(canonical),
  recordedExactSourceMatch:true,newKernelCheck:false,newExactImportCheck:false,sourceMatch,
  receipt,task:JSON.parse(artifactText.task),...(composition?{composedProof:composedMetadata(composition)}:{})}
 return {metadata,artifactText:composition?{...artifactText,composition:composition.files}:artifactText}
}

// MCP is deliberately read-only and defaults to metadata. Full mode exposes
// the exact text bytes so clients need not reserialize a linked submission.
export function sourceCertificate(name,artifacts='summary'){
 assert.ok(['summary','full'].includes(artifacts),'Unknown source certificate artifact mode')
 const {metadata,artifactText}=loadSourceCertificate(name)
 return artifacts==='full'?{...metadata,artifactText}:metadata
}

// CLI export is into a new directory, with exact immutable LF text bytes
// and a separate metadata manifest. Host comparison and support paths remain
// references to their existing reproducible cohort; this bundle is the
// primary standalone PA receipt, not a merged Mathlib module.
export function exportSourceCertificate(name,out){
 const {metadata,artifactText}=loadSourceCertificate(name),directory=resolve(out)
 mkdirSync(directory)
 for(const [file,text] of [['task.json',artifactText.task],['proof.json',artifactText.proof],
  ['Replay.lean',artifactText.replay],['evidence.json',artifactText.evidence],['source-match.json',pretty(metadata)]])
  writeFileSync(join(directory,file),text,{flag:'wx'})
 const exportedFiles=['task.json','proof.json','Replay.lean','evidence.json','source-match.json']
 // The standalone top-level receipt is conditional for a formal DAG. Keep
 // every exact component and formally discharged Lean source in its original
 // relative path under composition/, together with the audited manifest.
 for(const f of artifactText.composition??[]){
  const relative='composition/'+f.path,dest=join(directory,relative)
  mkdirSync(dirname(dest),{recursive:true});writeFileSync(dest,f.text,{flag:'wx'});exportedFiles.push(relative)
 }
 return {...metadata,directory,exportedFiles}
}

// A portable PA module from one recorded exact source is optional. Recheck
// its already linked submission with no additional linker rows; the actual
// task/proof/replay hashes must stay the same. The resulting module does not
// claim to reproduce the separately archived Mathlib host theorem.
export async function verifySourceCertificate(name){
 const {metadata,artifactText}=loadSourceCertificate(name)
 assert.equal(metadata.receipt.receiptSchema,undefined,'Compound module export currently requires a legacy receipt; use the portable standalone source certificate for a checked-stock receipt')
 const worker=prover([])
 try{
  const result=await worker.verify(JSON.parse(artifactText.task),JSON.parse(artifactText.proof),{receiptMode:'legacy'})
  assert.ok(result.ok&&result.kernel&&result.summary.standalone,'Recorded source certificate did not freshly verify')
  assert.deepEqual(result.evidence.sha256,metadata.receipt.sha256,'Rechecking source changed the pinned task/proof/replay lineage')
  return {result,sourceCertificate:{...metadata,newKernelCheck:true,exactHostIncluded:false}}
 }finally{await worker.close()}
}
