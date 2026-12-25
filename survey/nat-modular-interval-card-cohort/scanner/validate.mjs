import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {reportReplay,serialize} from '../peanlib-public/tools/records.mjs'
import {auditExactMode} from '../peanlib-public/tools/scope-coverage.mjs'
const root=path.resolve(process.argv[2]);const upstream=path.resolve('peanlib-public')
const prior=path.resolve('enat-concrete-next/package');const read=p=>fs.readFileSync([root,prior,upstream].map(q=>path.join(q,p)).find(q=>fs.existsSync(q)),'utf8')
const frag=JSON.parse(read('scope-evidence-fragment.json'));assert.equal(frag.entries.length,4)
const ids=new Set()
for (const entry of frag.entries){const c=entry.paCertificate,r=JSON.parse(read(c.evidence_path)),replay=read(c.replay_path)
const end='\nend Replay\n',i=replay.indexOf(end);assert.ok(i>0)
const raw=replay.slice(0,i+end.length)
assert.equal(serialize(reportReplay(r.id,read(c.task_path),read(c.proof_path),raw,replay,r.verification,r.standalone)),read(c.evidence_path))
const ex=c.exact_import;auditExactMode(entry,read(ex.comparison_path),read(ex.fresh_import_path));ids.add(c.evidence_path)}
assert.equal(ids.size,1);console.log('4 exact metadata checks and 1 existing primary stock receipts passed')
for(const [prefix,i] of [['survey/int-modeq-auto-cohort/','modeq_auto_0c884883ada34103']]){
 const r=JSON.parse(read(prefix+'evidence/'+i+'.json')),src=read(prefix+'replays/'+i+'.lean'),end='\nend Replay\n',pos=src.indexOf(end);assert.ok(pos>0)
 assert.equal(serialize(reportReplay(i,read(prefix+'tasks/'+i+'.json'),read(prefix+'proofs/'+i+'.json'),src.slice(0,pos+end.length),src,r.verification,r.standalone)),read(prefix+'evidence/'+i+'.json'))
}
console.log('1 independently checked also PA receipt record passed')

const rr=path.resolve('int-interval-mod-next/ratlib/survey/nnrat-complete-v10/evidence/ratfloor_a762bd4a81626b0f');
const R=JSON.parse(fs.readFileSync(path.join(rr,'evidence.json'),'utf8'));const src=fs.readFileSync(path.join(rr,'Replay.lean'),'utf8'),end='\nend Replay\n',pos=src.indexOf(end);assert.ok(pos>0);
assert.equal(serialize(reportReplay(R.id,fs.readFileSync(path.join(rr,'task.json'),'utf8'),fs.readFileSync(path.join(rr,'proof.json'),'utf8'),src.slice(0,pos+end.length),src,R.verification,R.standalone)),fs.readFileSync(path.join(rr,'evidence.json'),'utf8'));
console.log('Existing rational floor PA receipt reportReplay equality passed');
