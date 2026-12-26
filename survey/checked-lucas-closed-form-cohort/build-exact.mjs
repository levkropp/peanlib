import fs from 'node:fs';import path from 'node:path';import crypto from 'node:crypto';import {spawnSync} from 'node:child_process';import assert from 'node:assert/strict';
const [repo,scratch]=process.argv.slice(2).map(p=>path.resolve(p));if(!repo||!scratch)throw Error('node build-exact.mjs ABS_REPO EMPTY_SCRATCH');
if(fs.existsSync(scratch)&&fs.readdirSync(scratch).length)throw Error('scratch must be empty');fs.mkdirSync(scratch,{recursive:true});
const prefix='survey/checked-lucas-closed-form-cohort',base=path.join(repo,prefix),read=p=>fs.readFileSync(p,'utf8').replace(/\r\n/g,'\n'),sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const sources=new Map();
for(const {module,path:p,sha256} of JSON.parse(read(path.join(base,'build-module-sources.json')))){const t=read(path.join(repo,p));assert.equal(sha(t),sha256);sources.set(module,t)}
for(const m of ['LLClosedBaseReplay','LLClosedBaseLegacyBlockSupport','LLClosedBaseLLStrictNativeMinLinked','LLClosedBaseLLStrictNativeResidueLinked','LLClosedBaseLLStrictNativeMinHost','LLClosedTraceReplay','LLClosedAssocReplay','LLClosedCodesReplay','LLClosedHost','LLClosedPower','Exact','FreshExact'])sources.set(m,read(path.join(base,'evidence',m+'.lean')));
for(const [m,t] of sources)fs.writeFileSync(path.join(scratch,m+'.lean'),t);
const done=new Set(),active=new Set(),env={...process.env,LEAN_PATH:scratch+path.delimiter+(process.env.LEAN_PATH??'')};
function run(m){
 if(done.has(m))return;if(active.has(m))throw Error('cycle '+m);active.add(m);
 for(const line of sources.get(m).split('\n'))if(line.startsWith('import '))for(const n of line.split(/\s+/).slice(1))if(sources.has(n))run(n);
 const args=m==='FreshExact'?[m+'.lean']:['--root=.','-o',m+'.olean',m+'.lean'];const r=spawnSync('lean',args,{cwd:scratch,env,encoding:'utf8',maxBuffer:128*1024*1024});fs.writeFileSync(path.join(scratch,m+'.log'),(r.stdout??'')+(r.stderr??''));
 if(r.status!==0)throw Error(m+' failed (see '+scratch+')');console.log('stock PASS '+m);done.add(m);active.delete(m);
}
run('FreshExact');
assert.equal(read(path.join(scratch,'FreshExact.log')),read(path.join(base,'evidence/FreshExact.log')));
console.log('fresh exact raw source comparison matched immutable report');
