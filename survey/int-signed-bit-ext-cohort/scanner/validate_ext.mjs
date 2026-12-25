import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {reportReplay,serialize} from '../peanlib-public/tools/records.mjs'
import {auditExactMode} from '../peanlib-public/tools/scope-coverage.mjs'
const root=path.resolve(process.argv[2]);const upstream=path.resolve('peanlib-public')
const read=p=>fs.readFileSync(fs.existsSync(path.join(root,p))?path.join(root,p):path.join(upstream,p),'utf8')
const frag=JSON.parse(read('scope-evidence-fragment.json'));assert.equal(frag.entries.length,7)
const ids=new Set()
for (const entry of frag.entries){const c=entry.paCertificate,r=JSON.parse(read(c.evidence_path)),replay=read(c.replay_path)
const end='\nend Replay\n',i=replay.indexOf(end);assert.ok(i>0)
const raw=replay.slice(0,i+end.length)
assert.equal(serialize(reportReplay(r.id,read(c.task_path),read(c.proof_path),raw,replay,r.verification,r.standalone)),read(c.evidence_path))
const ex=c.exact_import;auditExactMode(entry,read(ex.comparison_path),read(ex.fresh_import_path));ids.add(c.evidence_path)}
assert.equal(ids.size,2);console.log('7 exact metadata checks and 2 stock upstream receipts passed')

const review=JSON.parse(read('scope-evidence-reviewed-pending-fragment.json'));assert.equal(review.entries.length,4);
for(const r of review.entries){assert.ok(!r.paCertificate.exact_import);assert.deepEqual(r.bridgeAxioms,['propext','Quot.sound']);assert.deepEqual(r.pointwiseProofAxioms,[]);const c=r.paCertificate,e=JSON.parse(read(c.evidence_path)),rep=read(c.replay_path),end='\nend Replay\n',i=rep.indexOf(end);assert.ok(i>0);assert.equal(serialize(reportReplay(e.id,read(c.task_path),read(c.proof_path),rep.slice(0,i+end.length),rep,e.verification,e.standalone)),read(c.evidence_path));}
console.log('4 reviewed pending entries have no exact-import record and stock primary receipts pass')
