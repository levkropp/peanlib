import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {reportReplay,serialize} from '../peanlib-public/tools/records.mjs'
import {auditExactMode} from '../peanlib-public/tools/scope-coverage.mjs'
const root=path.resolve(process.argv[2]);const upstream=path.resolve('peanlib-public')
const prior=path.resolve('enat-concrete-next/package');const read=p=>fs.readFileSync([root,prior,upstream].map(q=>path.join(q,p)).find(q=>fs.existsSync(q)),'utf8')
const frag=JSON.parse(read('scope-evidence-fragment.json'));assert.equal(frag.entries.length,54)
const ids=new Set()
for (const entry of frag.entries){const c=entry.paCertificate,r=JSON.parse(read(c.evidence_path)),replay=read(c.replay_path)
const end='\nend Replay\n',i=replay.indexOf(end);assert.ok(i>0)
const raw=replay.slice(0,i+end.length)
assert.equal(serialize(reportReplay(r.id,read(c.task_path),read(c.proof_path),raw,replay,r.verification,r.standalone)),read(c.evidence_path))
const ex=c.exact_import;auditExactMode(entry,read(ex.comparison_path),read(ex.fresh_import_path));ids.add(c.evidence_path)}
assert.equal(ids.size,3);console.log('54 exact metadata checks and 3 existing primary stock receipts passed')
for(const [prefix,i] of [['survey/int-signed-completion-cohort/','divext_auto_8023228f2c6e6f69'], ...['89db5769f79d04b3','de20b5d64ca96707','cf5130c66e05c95b'].map(s=>['survey/int-modeq-auto-cohort/','modeq_auto_'+s])]){
 const r=JSON.parse(read(prefix+'evidence/'+i+'.json')),src=read(prefix+'replays/'+i+'.lean'),end='\nend Replay\n',pos=src.indexOf(end);assert.ok(pos>0)
 assert.equal(serialize(reportReplay(i,read(prefix+'tasks/'+i+'.json'),read(prefix+'proofs/'+i+'.json'),src.slice(0,pos+end.length),src,r.verification,r.standalone)),read(prefix+'evidence/'+i+'.json'))
}
console.log('4 additional secondary PA receipt records passed')
