// Deterministic source-compatible exact raw reconstruction, never overwrites different bytes.
import assert from 'node:assert/strict'
import {existsSync,mkdirSync,realpathSync,lstatSync} from 'node:fs'
import {dirname,join,resolve,relative,isAbsolute,sep} from 'node:path'
import {root,artifactStorage,readArtifactBytes,json,sha} from './environment.mjs'
import {logicalArtifact} from './artifact-storage.mjs'
import {writeExclusiveAtomic,readBounded,MAX_RAW} from './compressed-proof-codec.mjs'
const args=process.argv.slice(2)
let dest,into=false
if(args[0]==='--dest'){args.shift();dest=resolve(args.shift()??'');assert.ok(dest!==resolve(root)&&!existsSync(dest),'Destination must be a new directory')}
else if(args[0]==='--into-checkout'){args.shift();dest=resolve(root);into=true}
else throw Error('Usage: node tools/materialize-proof-artifacts.mjs (--dest NEW_DIRECTORY|--into-checkout) (--all|LOGICAL_PATH...)')
const entries=artifactStorage.manifest.entries
const paths=args.length===1&&args[0]==='--all'?Object.keys(entries).sort():args
assert.ok(paths.length&&new Set(paths).size===paths.length,'Select unique registered logical paths')
for(const p of paths)assert.ok(logicalArtifact(p)&&Object.hasOwn(entries,p),'Unregistered proof '+p)
if(!into)mkdirSync(dest)
const realDest=realpathSync(dest)
function within(x){const q=relative(realDest,x);return q!==''&&!isAbsolute(q)&&q!=='..'&&!q.startsWith('..'+sep)}
const report=[]
for(const p of paths){
 const receiptPath=p.startsWith('proofs/')?'evidence/'+p.slice(7):p.slice(0,-'proof.json'.length)+'evidence.json'
 const receipt=json(receiptPath),expected=receipt.sha256.proof
 const raw=readArtifactBytes(p,expected)
 const output=join(realDest,p);assert.ok(within(resolve(output)),'Unsafe reconstruction path')
 let parent=realDest
 for(const component of p.split('/').slice(0,-1)){
  parent=join(parent,component);if(existsSync(parent)){const st=lstatSync(parent);assert.ok(st.isDirectory()&&!st.isSymbolicLink(),'Unsafe reconstruction parent '+parent)}else mkdirSync(parent)
  assert.ok(within(realpathSync(parent)),'Reconstruction parent path escaped destination')
 }
 if(existsSync(output)){assert.ok(into&&within(realpathSync(output)),'Unexpected output path in destination');assert.deepEqual(readBounded(output,MAX_RAW),raw,'Existing raw proof differs')}
 else writeExclusiveAtomic(output,raw)
 assert.equal(sha(readBounded(output,MAX_RAW)),expected)
 report.push({logicalPath:p,sha256:expected,bytes:raw.length})
}
console.log(JSON.stringify({schema:'peanlib-materialized-proof-artifacts-v1',destination:realDest,countsTowardCoverage:false,entries:report}))
