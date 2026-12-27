import assert from 'node:assert/strict'
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync,readdirSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {createHash} from 'node:crypto'
import {execFileSync} from 'node:child_process'
import {scopePath,maxShardBytes,serializeScopeLedger,readScopeSnapshot,migrateScopeLedger,appendScopeStorage,exportScopeLedger,readGitScopeSnapshot,exportGitScopeLedger} from '../tools/scope-ledger-storage.mjs'
const sha=b=>createHash('sha256').update(b).digest('hex')
const root=mkdtempSync(join(tmpdir(),'peanlib-scope-storage-'))
const path=join(root,scopePath)
mkdirSync(join(root,'sources'))
const header={schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1'}
const rows=[
 {source:'α.exact',sourceKind:'theorem',paCertificate:{exact_import:{axioms:[],source_type_axioms:[]}},statement:'x∀\n'},
 {source:'B.pending',sourceKind:'theorem',paCertificate:{exact_import:null}},
 {source:'C.def',sourceKind:'proposition-definition',paCertificate:null}
]
const old=serializeScopeLedger({...header,entries:rows})
writeFileSync(path,old)
function manifestEdit(fn){const m=JSON.parse(readFileSync(path,'utf8'));fn(m);writeFileSync(path,JSON.stringify(m,null,2)+'\n')}
try{
 const git=(...args)=>execFileSync('git',['-C',root,...args],{stdio:['ignore','pipe','pipe']}).toString('utf8').trim()
 git('init','-q');git('add','sources');git('-c','user.name=Storage Test','-c','user.email=test@example.invalid','commit','-qm','legacy fixture')
 const beforeCommit=git('rev-parse','HEAD')
 const prior=readScopeSnapshot(root)
 assert.equal(prior.legacyText,old);assert.equal(prior.logicalSHA256,sha(old))
 assert.throws(()=>migrateScopeLedger(root,'0'.repeat(64)),/snapshot changed/)
 const moved=migrateScopeLedger(root,prior.physicalSHA256)
 assert.equal(moved.legacyText,old);assert.equal(moved.logicalSHA256,prior.logicalSHA256)
 assert.deepEqual(moved.ledger.entries,rows);assert.ok(moved.manifest)
 assert.throws(()=>migrateScopeLedger(root),/already sharded/)
 const immutable=moved.manifest.shards[0],immutableBytes=readFileSync(join(root,immutable.path))
 const fresh={source:'D.new',sourceKind:'theorem',description:'a'.repeat(maxShardBytes/2)}
 const fresh2={source:'E.new',sourceKind:'theorem',description:'b'.repeat(maxShardBytes/2)}
 const merged={...moved.ledger,entries:[...rows,fresh,fresh2]}
 const out=appendScopeStorage(root,moved,merged)
 assert.deepEqual(out.ledger,merged);assert.equal(out.logicalSHA256,sha(serializeScopeLedger(merged)))
 assert.equal(out.manifest.shards.length,3);assert.deepEqual(readFileSync(join(root,immutable.path)),immutableBytes)
 assert.throws(()=>appendScopeStorage(root,moved,merged),/changed since candidate audit/)
 assert.throws(()=>appendScopeStorage(root,out,{...merged,entries:[...merged.entries,rows[0]]}),/Duplicate scope source/)
 assert.throws(()=>appendScopeStorage(root,out,{...merged,entries:[...merged.entries.slice(1),{source:'X'}]}),/changed existing rows|No scope entries/)
 git('add','sources');git('-c','user.name=Storage Test','-c','user.email=test@example.invalid','commit','-qm','sharded fixture')
 assert.equal(readGitScopeSnapshot(root,beforeCommit).legacyText,old)
 const fromGit=readGitScopeSnapshot(root,'HEAD');assert.equal(fromGit.logicalSHA256,out.logicalSHA256)
 const gitExport=exportGitScopeLedger(root,'HEAD',join(root,'export','git.json'));assert.equal(gitExport.sha256,out.logicalSHA256)
 const exported=join(root,'export','legacy.json');const result=exportScopeLedger(root,exported)
 assert.deepEqual(readFileSync(exported),Buffer.from(serializeScopeLedger(merged)));assert.equal(result.sha256,out.logicalSHA256)
 assert.throws(()=>exportScopeLedger(root,path),/canonical manifest/)
 assert.throws(()=>exportScopeLedger(root,exported),/EEXIST/)
 const intact=readFileSync(path)
 function bad(f,pattern){manifestEdit(f);assert.throws(()=>readScopeSnapshot(root),pattern);writeFileSync(path,intact)}
 bad(m=>m.shards[0].path='../outside.json',/Unsafe/)
 bad(m=>m.shards[0].bytes++,/size mismatch/)
 bad(m=>m.shards[0].rows++,/row count mismatch/)
 bad(m=>m.entryCount++,/total count mismatch/)
 bad(m=>m.logicalSHA256='0'.repeat(64),/Logical scope ledger SHA mismatch/)
 bad(m=>m.mathlibRevision='0'.repeat(40),/Mathlib pin mismatch/)
 bad(m=>m.shards.push(m.shards[0]),/Duplicate scope shard/)
 bad(m=>m.shards.reverse(),/Logical scope ledger SHA mismatch/)
 const shard=join(root,immutable.path)
 const corrupted=Buffer.from(immutableBytes);corrupted[5]^=1;writeFileSync(shard,corrupted)
 assert.throws(()=>readScopeSnapshot(root),/Scope shard SHA mismatch/);writeFileSync(shard,immutableBytes)
 // Lock contention leaves current manifest and shard set unchanged.
 mkdirSync(join(root,'.work','scope-ledger-write.lock'))
 assert.throws(()=>appendScopeStorage(root,out,{...merged,entries:[...merged.entries,{source:'F'}]}),/EEXIST/)
 assert.equal(readScopeSnapshot(root).physicalSHA256,out.physicalSHA256)
 rmSync(join(root,'.work','scope-ledger-write.lock'),{recursive:true})
 console.log('Scope storage legacy-byte identity, append, guard, corruption and export PASS')
}finally{rmSync(root,{recursive:true,force:true})}
