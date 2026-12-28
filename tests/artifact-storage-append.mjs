import assert from 'node:assert/strict'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import vm from 'node:vm'
import {fileURLToPath} from 'node:url'
import {loadStorage,validateManifest,appendManifest,browserRouteSource,legacyManifest,legacyManifestSHA256} from '../tools/artifact-storage.mjs'
import {unpack,sha256} from '../tools/compressed-proof-codec.mjs'
import {stageAdditive,auditAppend} from '../tools/stage-new-artifact-storage.mjs'
// The fixture can be independently supplied, or reconstructed from the
// repository's actual pinned receipts (including after they are packed).
const fixture=process.env.PEANLIB_APPEND_FIXTURE_ROOT
const repo=fileURLToPath(new URL('../',import.meta.url)),current=loadStorage(repo)
const oldSite=fs.readFileSync(fixture?path.join(fixture,'../actual-source/docs/site.js'):new URL('./fixtures/artifact-storage-append-old-site.js',import.meta.url),'utf8')
const site=fs.readFileSync(new URL('../docs/site.js',import.meta.url),'utf8')
const manifest=Buffer.from(JSON.stringify(legacyManifest(current.manifest))+'\n')
assert.equal(sha256(manifest),legacyManifestSHA256)
const root=fs.mkdtempSync(path.join(os.tmpdir(),'append-fixture-')),packet=fs.mkdtempSync(path.join(os.tmpdir(),'append-packet-'))
const get=(p)=>fs.readFileSync(p),write=(r,p,b)=>{fs.mkdirSync(path.dirname(path.join(r,p)),{recursive:true});fs.writeFileSync(path.join(r,p),b)}
const old=JSON.parse(manifest),before=sha256(manifest),mf='sources/artifact-storage.json'
const p1='survey/test-append-legacy/proof.json',p2='survey/test-append-checked/proof.json'
const id='nat_add_mul_modulus_mod_eq_iff',l=fixture?path.join(fixture,'legacy'):repo,c=fixture?path.join(fixture,'checked'):path.join(repo,'survey/checked-bernoulli-polynomial-coefficient-recovered/semantic')
const le=get(path.join(l,'evidence',id+'.json')),lr=JSON.parse(le),legacyRaw=unpack(get(path.join(l,'proofs',id+'.json.pnc')),lr.sha256.proof)
const checkedProof=fixture?get(path.join(c,'proof.json')):current.bytes('survey/checked-bernoulli-polynomial-coefficient-recovered/semantic/proof.json',JSON.parse(get(path.join(c,'evidence.json'))).sha256.proof)
const fixtureData=[
 [p1,{proof:legacyRaw,task:get(path.join(l,'tasks',id+'.json')),replay:get(path.join(l,'replays',id+'.lean')),receipt:le}],
 [p2,{proof:checkedProof,task:get(path.join(c,'task.json')),replay:get(path.join(c,'Replay.lean')),receipt:get(path.join(c,'evidence.json'))}]
]
try{
 write(root,mf,manifest)
 const rows=fixtureData.map(([p,bs])=>{
  const dir=p.slice(0,-'proof.json'.length),names={proof:'proof.json',task:'task.json',replay:'Replay.lean',receipt:'evidence.json'}
  for(const [k,b] of Object.entries(bs)){write(root,dir+names[k],b);write(packet,dir+names[k],b)}
  return {path:p,rawArchiveRevision:null,sha256:Object.fromEntries(Object.entries(bs).map(([k,b])=>[k,sha256(b)]))}
 })
 const plan=(entries)=>Buffer.from(JSON.stringify({independentPacketRoot:packet,entries})+'\n')
 const stage=(b,sha=before)=>stageAdditive(root,b,sha256(b),sha)
 const b=plan(rows),bad=plan([{...rows[0],rawArchiveRevision:'main'}])
 assert.throws(()=>stage(bad));assert.deepEqual(get(path.join(root,mf)),manifest)
 assert.throws(()=>stage(b,'0'.repeat(64)));assert.deepEqual(get(path.join(root,mf)),manifest)
 fs.mkdirSync(path.join(root,mf+'.append.lock'));assert.throws(()=>stage(b));fs.rmdirSync(path.join(root,mf+'.append.lock'))
 const wrong=structuredClone(rows);wrong[0].sha256.receipt='0'.repeat(64);assert.throws(()=>stage(plan(wrong)));assert.deepEqual(get(path.join(root,mf)),manifest)
 const tampered=path.join(packet,p1);fs.appendFileSync(tampered,'X');assert.throws(()=>stage(b));write(packet,p1,legacyRaw)
 const largeTampered=path.join(packet,p2);write(packet,p2,Buffer.from('wrong'));assert.throws(()=>stage(b),/Independent packet byte mismatch/);write(packet,p2,checkedProof)
 const report=stage(b),store=loadStorage(root)
 assert.equal(Object.keys(store.manifest.entries).length,3821)
 for(const [p,e] of Object.entries(old.entries))assert.deepEqual(store.entry(p),e)
 assert.equal(store.effectiveRawRevision(p1),null);assert.equal(store.effectiveRawRevision('proofs/'+id+'.json'),old.historicRawRevision)
 assert.deepEqual(store.bytes(p1),legacyRaw);assert.deepEqual(store.bytes(p2),fixtureData[1][1].proof)
 assert.equal(auditAppend(root,b,sha256(b),manifest,before,report).added,2)
 assert.throws(()=>stage(b,report.afterSHA))
 const v2=store.manifest,missing=structuredClone(v2);delete missing.entries[p1].rawArchiveRevision;assert.throws(()=>validateManifest(missing))
 const changed=structuredClone(v2);changed.entries['proofs/'+id+'.json'].rawSHA256='0'.repeat(64);assert.throws(()=>validateManifest(changed))
 const routes=browserRouteSource(v2),oldRoutes='globalThis.PeanlibArtifactStorage='+JSON.stringify({['proofs/'+id+'.json']:1})+';globalThis.PeanlibArtifactHistoricRevision='+JSON.stringify(old.historicRawRevision)
 const ui=(r,s)=>{const x=vm.createContext({document:{getElementById:()=>null,addEventListener:()=>{}},addEventListener:()=>{},location:{protocol:'https:'}});vm.runInContext(r,x);vm.runInContext(s,x);return x.PeanlibUI}
 assert.ok(ui(routes,site).file('proofs/'+id+'.json','Proof').includes(old.historicRawRevision))
 assert.ok(ui(oldRoutes,site).file('proofs/'+id+'.json','Proof').includes(old.historicRawRevision))
 for(const s of [oldSite,site]){assert.ok(ui(routes,s).file(p1,'Proof').includes('.pnc'));assert.ok(!ui(routes,s).file(p1,'Proof').includes('Raw archive'))}
 // Delete ONLY synthetic test copies, never real production originals.
 for(const [p] of fixtureData)fs.unlinkSync(path.join(root,p))
 assert.equal(auditAppend(root,b,sha256(b),manifest,before,report).added,2)
 const wire=get(path.join(root,p1+'.pnc')),corrupt=Buffer.from(wire);corrupt[24]^=1;write(root,p1+'.pnc',corrupt);assert.throws(()=>auditAppend(root,b,sha256(b),manifest,before,report));write(root,p1+'.pnc',wire)
 console.log(JSON.stringify({status:'APPEND PRODUCTION SOURCE FIXTURE PASS',legacyRows:3819,actualReceiptSchemas:fixtureData.map(x=>JSON.parse(x[1].receipt).receiptSchema??'legacy'),rows:report.rows,rawPackedOnlyIndependentAudit:true,oldRowsUnchanged:true,lockCAS:true,negativeReceiptAndPacket:true,opaqueArchivePolicy:true,oldNewUI:true,countsTowardCoverage:false},null,2))
}finally{fs.rmSync(root,{recursive:true,force:true});fs.rmSync(packet,{recursive:true,force:true})}
