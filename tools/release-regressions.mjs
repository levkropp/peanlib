import assert from 'node:assert/strict';
import {spawn} from 'node:child_process';
import {performance} from 'node:perf_hooks';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {here,sha,root} from './environment.mjs';
import {readScopeSnapshot} from './scope-ledger-storage.mjs';

// Opt-in frozen-release schedule. These are the same ten commands used in
// the established sequential release gate; only independent checks overlap.
// The broader tools/test.mjs --quick is not replaced by this command.
const suites=[
  ['mcp'],
  ['scope-ui','scope-home','scope-details','observatory-ui','semantic-evidence',
   'landmarks-source','unindexed-landmark-evidence','composed-certificate','scope-coverage'],
];
const names=suites.flat();
assert.equal(names.length,10);assert.equal(new Set(names).size,10);
const [reportFlag,report,...extra]=process.argv.slice(2);
assert.ok(reportFlag==='--report'&&typeof report==='string'&&/^\.work\/[A-Za-z0-9_-]+\.json$/.test(report)&&!extra.length,
  'Usage: node tools/release-regressions.mjs --report .work/unique-release-name.json');
const files=['sources/semantic-evidence.json','sources/mathlib.json',
  'sources/comparisons.json','sources/landmarks.json','sources/top500.json','sources/unindexed-landmark-evidence.json','sources/landmark-construction-evidence.json','pa.json',
  'docs/header.js','docs/index.html','docs/map.js','docs/landmarks.js','docs/landmarks-view.js','tools/construction-landmarks.mjs','README.md'];
const snapshot=()=>({...readScopeSnapshot(root).files,...Object.fromEntries(files.map(path=>[path,sha(readFileSync(here(path)))]))});
const before=snapshot(),start=performance.now(),outcomes=[];
mkdirSync(here('.work'),{recursive:true});
// A report path is reserved before starting; never overwrite a prior run.
writeFileSync(here(report),JSON.stringify({schema:'peanlib-release-regressions-v1',status:'running',inputs:before},null,2)+'\n',{flag:'wx'});
async function run(name){
  return new Promise(resolve=>{
    const args=[`tests/${name}.mjs`],begin=performance.now();
    console.log('START',name);
    const child=spawn(process.execPath,args,{cwd:root,env:process.env,windowsHide:true,stdio:['ignore','pipe','pipe']});
    let settled=false;
    function finish(code,signal,error){
      if(settled)return;settled=true;
      const result={name,command:['node',...args],exit:code,signal:signal??null,seconds:(performance.now()-begin)/1000};
      if(error)result.error=error.message;
      outcomes.push(result);console.log(code===0?'PASS':'FAIL',name,result.seconds.toFixed(1)+'s');resolve();
    }
    for(const stream of [child.stdout,child.stderr])stream?.on('data',b=>process.stdout.write(`[${name}] ${b}`));
    child.once('error',e=>finish(null,null,e));
    child.once('close',(code,signal)=>finish(code,signal));
  });
}
// Exactly two lanes; run each member even if a prior member fails, then
// wait for both complete. Tests already use isolated per-run scratch paths.
const results=await Promise.allSettled(suites.map(async suite=>{for(const name of suite)await run(name)}));
const after=snapshot(),same=JSON.stringify(before)===JSON.stringify(after);
const all=outcomes.length===names.length&&new Set(outcomes.map(x=>x.name)).size===names.length&&names.every(n=>outcomes.some(x=>x.name===n&&x.exit===0));
const record={schema:'peanlib-release-regressions-v1',status:'complete',ok:all&&same&&results.every(x=>x.status==='fulfilled'),inputs:before,inputsUnchanged:same,seconds:(performance.now()-start)/1000,outcomes};
writeFileSync(here(report),JSON.stringify(record,null,2)+'\n');console.log(JSON.stringify(record));
if(!record.ok)process.exitCode=1;
