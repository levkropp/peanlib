import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {reportReplay,serialize} from '../peanlib-public/tools/records.mjs'
import {auditExactMode} from '../peanlib-public/tools/scope-coverage.mjs'
const root=path.resolve(process.argv[2]);const upstream=path.resolve('peanlib-int-signed-completion-6exact-20261225.zip')
const read=p=>fs.existsSync(path.join(root,p))?fs.readFileSync(path.join(root,p),'utf8'):execFileSync('unzip',['-p',upstream,p],{encoding:'utf8',maxBuffer:20*1024*1024})
const frag=JSON.parse(read('scope-evidence-fragment.json'));assert.equal(frag.entries.length,7)
const ids=new Set()
for (const entry of frag.entries){const c=entry.paCertificate,r=JSON.parse(read(c.evidence_path)),replay=read(c.replay_path)
const end='\nend Replay\n',i=replay.indexOf(end);assert.ok(i>0)
const raw=replay.slice(0,i+end.length)
assert.equal(serialize(reportReplay(r.id,read(c.task_path),read(c.proof_path),raw,replay,r.verification,r.standalone)),read(c.evidence_path))
const ex=c.exact_import;auditExactMode(entry,read(ex.comparison_path),read(ex.fresh_import_path));ids.add(r.id)}
assert.equal(ids.size,3);console.log('7 exact metadata checks and 3 stock receipts passed (1 upstream)')
