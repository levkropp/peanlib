import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {reportReplay,serialize} from '../peanlib-public/tools/records.mjs'
import {auditExactMode} from '../peanlib-public/tools/scope-coverage.mjs'
const root=path.resolve(process.argv[2]);
const read=p=>fs.readFileSync(path.join(root,p),'utf8')
const frag=JSON.parse(read('scope-evidence-fragment.json'));
assert.ok(frag.entries.length>0)
const ids=new Set();
for(const entry of frag.entries){
 const c=entry.paCertificate, r=JSON.parse(read(c.evidence_path)), replay=read(c.replay_path)
 const end='\nend Replay\n',i=replay.indexOf(end); assert.ok(i>0)
 const raw=replay.slice(0,i+end.length)
 const fresh=reportReplay(r.id,read(c.task_path),read(c.proof_path),raw,replay,r.verification,r.standalone)
 assert.equal(serialize(fresh),read(c.evidence_path))
 const ex=c.exact_import
 auditExactMode(entry,read(ex.comparison_path),read(ex.fresh_import_path))
 ids.add(r.id)
}
assert.equal(ids.size,frag.entries.length)
console.log(frag.entries.length+' exact checks and stock strict receipts passed')
