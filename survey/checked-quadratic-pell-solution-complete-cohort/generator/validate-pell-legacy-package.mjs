import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {reportReplay,serialize,standaloneSource} from '../tools/records.mjs'
import {auditExactMode} from '../tools/scope-coverage.mjs'
const p=path.resolve(process.argv[2]),read=f=>fs.readFileSync(path.join(p,f),'utf8')
const frag=JSON.parse(read('scope-evidence-fragment.json'));assert.ok(frag.entries.length>0)
for(const entry of frag.entries){
 const c=entry.paCertificate,r=JSON.parse(read(c.evidence_path)),src=read(c.replay_path)
 assert.equal(r.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081')
 assert.equal(r.receiptSchema,undefined)
 const tail=standaloneSource('')
 assert.ok(src.endsWith(tail))
 const raw=src.slice(0,-tail.length)
 assert.equal(serialize(reportReplay(r.id,read(c.task_path),read(c.proof_path),raw,src,r.verification,r.standalone)),read(c.evidence_path))
 auditExactMode(entry,read(c.exact_import.comparison_path),read(c.exact_import.fresh_import_path))
}
console.log('fresh exact raw source record and official legacy stock receipt verified')
