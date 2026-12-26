import {readFileSync,writeFileSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath,pathToFileURL} from 'node:url'
import {spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {validateSupplementalAppend} from './candidate/supplemental-append-audit.mjs'
const repo=join(process.env.USERPROFILE??process.env.HOME,'peanlib'),here=dirname(fileURLToPath(import.meta.url))
const {loadCatalog}=await import(pathToFileURL(join(repo,'survey','catalog.mjs')).href)
const {supplementalCoverage}=await import(pathToFileURL(join(repo,'tools','scope-coverage.mjs')).href)
const got=spawnSync('git',['-C',repo,'show','HEAD:sources/scope-evidence.json'],{maxBuffer:64*1024*1024})
assert.equal(got.status,0,got.stderr.toString())
const full=JSON.parse(got.stdout),snapshotSHA=createHash('sha256').update(got.stdout).digest('hex')
const groups=['list-vector-indexes','list-rotate-slow']
const fresh=full.entries.filter(e=>e.paCertificate?.exact_import&&groups.some(c=>e.paCertificate.exact_import.comparison_path===`survey/finite-data/${c}/receipt/GroupedPort.lean`))
assert.equal(fresh.length,48)
const names=new Set(fresh.map(e=>e.source)),baseLedger={...full,entries:full.entries.filter(e=>!names.has(e.source))}
const merged={...baseLedger,entries:[...baseLedger.entries,...fresh]}
const t0=performance.now(),catalog=loadCatalog(),catalogMs=performance.now()-t0
const timings=[]
function timedCoverage(c,compared,translated,l){
 const t=performance.now(),result=supplementalCoverage(c,compared,translated,l)
 timings.push({entries:l.entries.length,ms:performance.now()-t,exact:result.exact.length,pending:result.pending.length})
 return result
}
const result=validateSupplementalAppend({catalog,ledger:baseLedger,entries:fresh,coverage:timedCoverage,incremental:true})
assert.equal(result.fresh.length,48)
const direct=timedCoverage(catalog,new Map(),new Map(),merged)
assert.deepEqual(result.combined,direct,'Full actual global audit differs from disjoint append audit')
assert.equal(timings.length,3)
const tests=[]
function rejects(label,fn){assert.throws(fn);tests.push(label)}
const exists={source:'old'},candidate={source:'new'},fixtureLedger={entries:[exists]};const base={exact:[{name:'old'}],pending:[]}
function fixtureCoverage(c,x,y,l){return l===fixtureLedger?base:{exact:l.entries.map(e=>({name:e.source})),pending:[]}}
const good=validateSupplementalAppend({catalog:null,ledger:fixtureLedger,entries:[candidate],coverage:fixtureCoverage,incremental:true})
assert.deepEqual(good.combined,{exact:[{name:'old'},{name:'new'}],pending:[]})
rejects('duplicate proposed source',()=>validateSupplementalAppend({catalog:null,ledger:fixtureLedger,entries:[candidate,candidate],coverage:fixtureCoverage,incremental:true}))
rejects('changed existing source',()=>validateSupplementalAppend({catalog:null,ledger:fixtureLedger,entries:[{...exists,changed:true}],coverage:fixtureCoverage,incremental:true}))
rejects('missing exact appended source',()=>validateSupplementalAppend({catalog:null,ledger:fixtureLedger,entries:[candidate],coverage:(c,x,y,l)=>l===fixtureLedger?base:{exact:[],pending:[{name:'new'}]},incremental:true}))
rejects('wrong appended source identity',()=>validateSupplementalAppend({catalog:null,ledger:fixtureLedger,entries:[candidate],coverage:(c,x,y,l)=>l===fixtureLedger?base:{exact:[{name:'wrong'}],pending:[]},incremental:true}))
const poisoned=structuredClone(fresh[0]);poisoned.paCertificate.proof_sha256='0'.repeat(64)
rejects('actual fresh receipt hash mismatch',()=>supplementalCoverage(catalog,new Map(),new Map(),{...baseLedger,entries:[poisoned]}))
const summary={catalog_ms:catalogMs,committedLedgerSHA256:snapshotSHA,fullEntries:full.entries.length,selectedNewExact:fresh.length,timings,legacyMetadataMs:timings[0].ms+timings[2].ms,incrementalMetadataMs:timings[0].ms+timings[1].ms,exactCombinedRows:direct.exact.length,pendingRows:direct.pending.length,tests}
writeFileSync(join(here,'append-audit-measurement.json'),JSON.stringify(summary,null,2)+'\n')
console.log(JSON.stringify(summary))
