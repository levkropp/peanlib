import assert from 'node:assert/strict'
import {existsSync,readFileSync,mkdirSync,mkdtempSync,writeFileSync,rmSync} from 'node:fs'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
import vm from 'node:vm'
import {root,artifactStorage,readArtifactBytes,json,sha} from '../tools/environment.mjs'
import {receipt} from '../tools/records.mjs'
import {loadStorage,packEntry,storageManifest} from '../tools/artifact-storage.mjs'
const canonical='nat_add_mul_modulus_mod_eq_iff',cp='proofs/'+canonical+'.json',sp='survey/cloud-elliptic-atom-exact/evidence/index-receipt/proof.json'
const r=receipt(canonical);assert.equal(sha(readArtifactBytes(cp,r.sha256.proof)),r.sha256.proof)
const leaf=json('survey/cloud-elliptic-atom-exact/evidence/index-receipt/evidence.json');assert.equal(sha(readArtifactBytes(sp,leaf.sha256.proof)),leaf.sha256.proof)
for(const protocol of ['file:','https:']){
 const ctx=vm.createContext({document:{getElementById:()=>null,addEventListener:()=>{}},addEventListener:()=>{},location:{protocol}})
 if(existsSync(join(root,'docs/artifact-storage.js')))vm.runInContext(readFileSync(join(root,'docs/artifact-storage.js'),'utf8'),ctx)
 vm.runInContext(readFileSync(join(root,'docs/site.js'),'utf8'),ctx)
 for(const p of [cp,sp]){const e=artifactStorage.entry(p),html=ctx.PeanlibUI.file(p,'Proof');if(e){assert.ok(html.includes(p+'.pnc'));assert.ok(html.includes('guide.html#compressed-artifacts'));const rev=artifactStorage.effectiveRawRevision(p);if(rev)assert.ok(html.includes('https://github.com/levkropp/peanlib/blob/'+rev+'/'+p));else assert.ok(!html.includes('Raw archive'));assert.throws(()=>readArtifactBytes(p,'0'.repeat(64)))}else assert.ok(!html.includes('.pnc'))}
 assert.ok(!ctx.PeanlibUI.file('replays/'+canonical+'.lean','Replay').includes('.pnc'))
}
const dir=mkdtempSync(join(tmpdir(),'peanlib-storage-regression-'))
try{
 for(const d of ['sources','proofs','evidence'])mkdirSync(join(dir,d))
 const p='proofs/x.json',raw=Buffer.from('["pa",["=",0,0],"rfl"]\n'.repeat(100)),f=join(dir,p),mf=join(dir,storageManifest)
 writeFileSync(f,raw);assert.throws(()=>packEntry(dir,p,'0'.repeat(64)));const e=packEntry(dir,p,sha(raw));const m={schemaVersion:1,format:'peanis/compressed-proof/v1',historicRawRevision:'a'.repeat(40),entries:{[p]:e}},store=x=>writeFileSync(mf,JSON.stringify(x))
 store(m);writeFileSync(join(dir,'evidence/x.json'),JSON.stringify({sha256:{proof:'0'.repeat(64)}}));assert.throws(()=>loadStorage(dir).cliBytes(f));writeFileSync(join(dir,'evidence/x.json'),JSON.stringify({sha256:{proof:sha(raw)}}));assert.deepEqual(loadStorage(dir).cliBytes(f),raw);assert.deepEqual(loadStorage(dir).bytes(p),raw);assert.throws(()=>loadStorage(dir).bytes(p,'0'.repeat(64)))
 const wire=readFileSync(f+'.pnc'),bad=Buffer.from(wire);bad[24]^=1;writeFileSync(f+'.pnc',bad);assert.throws(()=>loadStorage(dir).bytes(p));writeFileSync(f+'.pnc',wire)
 const badRaw=Buffer.from(raw);badRaw[1]^=1;writeFileSync(f,badRaw);assert.throws(()=>loadStorage(dir).bytes(p));writeFileSync(f,raw)
 store({...m,entries:{'../proof.json':e}});assert.throws(()=>loadStorage(dir));store({...m,entries:{'replays/x.lean':e}});assert.throws(()=>loadStorage(dir));store({...m,entries:{[p]:{...e,rawSHA256:'0'.repeat(64)}}});assert.throws(()=>loadStorage(dir).bytes(p));store(m);assert.deepEqual(loadStorage(dir).bytes(p),raw)
}finally{rmSync(dir,{recursive:true,force:true})}
console.log('Proof storage: canonical and original supplemental receipt digest, web routes and historical raw link, Replay exclusion, expected digest, tamper/unsafe path/false manifest fail closed PASS')
