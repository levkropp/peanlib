// Cheap read-only assignment/staging guard. It is deliberately not proof
// verification and does not apply to exact-source upgrades.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const digest=b=>createHash('sha256').update(b).digest('hex');
const registry='sources/semantic-evidence.json';
const recordPath=/^survey\/(?:[A-Za-z0-9_-]+\/)+semantic-evidence\.json$/;
const hex=/^[a-f0-9]{64}$/;
export function readSemanticSourceIndex(root){
  root=resolve(root);const read=p=>readFileSync(join(root,p)),initial=read(registry),m=JSON.parse(initial),sha=digest(initial);
  assert.equal(m.schema,'peanlib-semantic-evidence-v1');
  assert.equal(m.mathlibRevision,'0df444a360eaa60ab8c11dca51a86af692955474');
  assert.equal(m.leanVersion,'4.33.1');assert.ok(Array.isArray(m.entries));
  const index=new Map();
  for(const row of m.entries){
    assert.match(row.path,recordPath);assert.match(row.sha256,hex);
    const bytes=read(row.path);assert.equal(digest(bytes),row.sha256,'Semantic record hash differs: '+row.path);
    const m=JSON.parse(bytes);assert.equal(m.tier,'semantic_equivalence_only');assert.equal(m.countsTowardExactCoverage,false);
    assert.ok(typeof m.source==='string'&&m.source.length>0,'Missing case-sensitive source declaration');
    assert.ok(!index.has(m.source),'Existing duplicate semantic slot '+m.source);
    index.set(m.source,{source:m.source,recordPath:row.path,recordSHA256:row.sha256});
  }
  assert.equal(digest(read(registry)),sha,'Registry changed during preflight');
  return {registrySHA256:sha,index};
}
export function semanticAppendPreflight(root,names,{expectedRegistrySHA256}={}){
  assert.ok(Array.isArray(names)&&names.length&&names.every(n=>typeof n==='string'&&n.length&&n.trim()===n&&!n.startsWith('--')),'Specify exact source declaration names');
  const {registrySHA256,index}=readSemanticSourceIndex(root);
  if(expectedRegistrySHA256!==undefined)assert.equal(registrySHA256,expectedRegistrySHA256,'Registry changed since assignment; repeat against fresh snapshot');
  const seen=new Set(),duplicateRequested=[],alreadyRegistered=[];
  for(const n of names){if(seen.has(n))duplicateRequested.push(n);else{seen.add(n);if(index.has(n))alreadyRegistered.push(index.get(n));}}
  return {ok:!duplicateRequested.length&&!alreadyRegistered.length,registrySHA256,registeredSources:index.size,names,duplicateRequested,alreadyRegistered,newKernelCheck:false,newCoverageCredit:false,scope:'metadata-only semantic append guard; exact-source upgrades are not blocked'};
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
  const args=process.argv.slice(2);let expectedRegistrySHA256;
  if(args[0]==='--expect-registry'){args.shift();expectedRegistrySHA256=args.shift();assert.match(expectedRegistrySHA256,hex);}
  const r=semanticAppendPreflight(process.cwd(),args,{expectedRegistrySHA256});console.log(JSON.stringify(r,null,2));if(!r.ok)process.exitCode=2;
}
