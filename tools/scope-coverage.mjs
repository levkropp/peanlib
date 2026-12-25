// Supplementary proof evidence is independent of the scanner's canonical port
// ledger. Every source name is checked and de-duplicated against that ledger.
import assert from 'node:assert/strict'
import {dirname} from 'node:path'
import {json,read,sha,pin} from './environment.mjs'
import {reportReplay} from './records.mjs'
const normalized=p=>p.replaceAll('\\','/')
export function supplementalCoverage(catalog,compared,translated,ledger=json('sources/scope-evidence.json')){
  assert.equal(ledger.mathlibRevision,catalog.manifest.revision)
  assert.equal(ledger.leanVersion,'4.33.1')
  const sourceNames=new Map(),ambiguous=new Set()
  for(const {path,decls}of catalog.files.values())for(const [name,line,kind]of decls)if(kind==='t'){
    if(sourceNames.has(name))ambiguous.add(name)
    sourceNames.set(name,{path,line})
  }
  const seen=new Set(),exact=[],pending=[]
  for(const entry of ledger.entries){
    if(entry.sourceKind!=='theorem'||!entry.paCertificate)continue
    const name=entry.source,c=entry.paCertificate
    assert.ok(!seen.has(name)&&sourceNames.has(name)&&!ambiguous.has(name),'Unknown or duplicate supplementary source '+name);seen.add(name)
    const base=normalized(dirname(c.evidence_path)),taskPath=c.task_path??base+'/task.json',proofPath=c.proof_path??base+'/proof.json',replayPath=c.replay_path??base+'/Replay.lean'
    const receipt=json(c.evidence_path),task=read(taskPath),proof=read(proofPath),replay=read(replayPath)
    const end='\nend Replay\n',pos=replay.indexOf(end);assert.ok(pos>0,name+' missing replay terminator')
    assert.deepEqual(reportReplay(receipt.id,task,proof,replay.slice(0,pos+end.length),replay,receipt.verification,receipt.standalone),receipt,name+' proof receipt mismatch')
    assert.equal(receipt.peanis,pin);assert.equal(receipt.theory,'pa');assert.equal(receipt.sha256.task,c.task_sha256);assert.equal(receipt.sha256.proof,c.proof_sha256);assert.equal(receipt.sha256.replay,c.replay_sha256)
    const e=c.exact_import
    const row={name,...sourceNames.get(name),task:receipt.sha256.task,taskPath,proofPath,replayPath,evidencePath:c.evidence_path,exact:e??null}
    if(e){
      assert.ok(e.kernel&&e.fresh_import,name+' missing exact import audit');assert.deepEqual(e.axioms,[]);assert.deepEqual(e.additional_premises,[])
      assert.equal(sha(read(e.comparison_path)),e.comparison_sha256);assert.equal(sha(read(e.fresh_import_path)),e.fresh_import_sha256)
      if(!compared.has(name))exact.push(row)
    }else if(!compared.has(name)&&!translated.has(name))pending.push(row)
  }
  return {exact,pending}
}

// These are source-name sets, not counts of certificates. A supplemental exact
// proof can close a comparison whose older canonical translation stays on record.
export function combinedCoverage(targets,compared,translated,supplemental){
 const exact=new Set([...compared.keys(),...supplemental.exact.map(r=>r.name)])
 const pending=new Set([...translated.keys(),...supplemental.pending.map(r=>r.name)])
 for(const name of exact)pending.delete(name)
 const directOpen=[...targets.keys()].filter(name=>!exact.has(name)&&!pending.has(name))
 return {totalVerified:exact.size,totalAwaitingMatch:pending.size,totalDirectAwaitingProof:directOpen.length}
}
