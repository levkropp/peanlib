import assert from 'node:assert/strict'
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {createHash} from 'node:crypto'
import {scopePath,serializeScopeLedger,migrateScopeLedger,readScopeSnapshot,renameScopeFreshReportPath} from '../tools/scope-ledger-storage.mjs'
const sha=b=>createHash('sha256').update(b).digest('hex')
const root=mkdtempSync(join(tmpdir(),'peanlib-report-path-repair-'))
const old='survey/example/ExactImport-SameCycle_conj.log',next='survey/example/ExactImport-SameCycle_upper_conj.log',lower='survey/example/ExactImport-sameCycle_conj.log'
const raw=Buffer.from('original exact upper report\n'),other=Buffer.from('distinct lower report\n')
const row=(source,path,bytes)=>({source,sourceKind:'theorem',paCertificate:{proof_sha256:'a'.repeat(64),exact_import:{kernel:true,fresh_import:true,normalized:true,fresh_import_report_path:path,fresh_import_report_sha256:sha(bytes)}}})
try{
 mkdirSync(join(root,'sources'));mkdirSync(join(root,'survey/example'),{recursive:true})
 writeFileSync(join(root,old),raw);writeFileSync(join(root,lower),other);writeFileSync(join(root,next),other)
 const ledger={schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[row('SameCycle.conj',old,raw),row('sameCycle_conj',lower,other)]}
 writeFileSync(join(root,scopePath),serializeScopeLedger(ledger));const prior=migrateScopeLedger(root)
 assert.throws(()=>renameScopeFreshReportPath(root,prior,'SameCycle.conj',old,next,sha(raw)),/Renamed report digest mismatch/)
 assert.throws(()=>renameScopeFreshReportPath(root,prior,'SameCycle.conj',old,lower,sha(raw)),/distinct safe report paths/)
 assert.equal(readScopeSnapshot(root).physicalSHA256,prior.physicalSHA256)
 writeFileSync(join(root,next),raw)
 const result=renameScopeFreshReportPath(root,prior,'SameCycle.conj',old,next,sha(raw))
 const now=result.snapshot
 assert.equal(now.legacyText,prior.legacyText.replace(JSON.stringify(old),JSON.stringify(next)))
 assert.equal(now.ledger.entries.length,2)
 assert.deepEqual(now.ledger.entries[1],ledger.entries[1])
 assert.deepEqual(readFileSync(join(root,old)),readFileSync(join(root,next)))
 assert.equal(sha(readFileSync(join(root,lower))),sha(other))
 assert.equal(sha(readFileSync(join(root,result.retiredShard.path))),result.retiredShard.sha256)
 assert.ok(!now.manifest.shards.some(s=>s.path===result.retiredShard.path))
 assert.throws(()=>renameScopeFreshReportPath(root,prior,'SameCycle.conj',old,next,sha(raw)),/changed since candidate audit/)
 console.log('Scope fresh report path maintenance: exact byte/digest guard, casefold guard, one metadata field, immutable replacement shard, untouched other row, stale snapshot rejection PASS')
}finally{rmSync(root,{recursive:true,force:true})}
