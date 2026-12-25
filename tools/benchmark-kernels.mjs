// Opt-in compatibility and timing probe. Never modifies toolchain pins,
// evidence receipts, build artifacts or source coverage; no automatic downloads.
import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {performance} from 'node:perf_hooks'
const pinned='4.33.1', defaultFiles=[
  'survey/fin-linear/evidence/fin_4d16143f95f87e67/Replay.lean',
  'survey/pnat-gcd/receipts/gcd_mul_lcm/Replay.lean',
  'replays/even_eq_of_totient_eq_totient.lean'
]
const args=process.argv.slice(2),files=[];let stock,slean,rounds=2
for(let i=0;i<args.length;i++){
  const flag=args[i],value=args[++i];assert.ok(value&&!value.startsWith('--'),'Missing value: '+flag)
  if(flag==='--stock')stock=resolve(value)
  else if(flag==='--slean')slean=resolve(value)
  else if(flag==='--file')files.push(value)
  else if(flag==='--rounds')rounds=Number(value)
  else throw Error('Unknown flag: '+flag)
}
assert.ok(stock&&slean&&stock!==slean,'Supply separate --stock PATH and --slean PATH executables')
assert.ok(Number.isSafeInteger(rounds)&&rounds>=1&&rounds<=6,'--rounds must be 1 through 6')
const env={...process.env,SLEAN_CDN:'0'};delete env.LEAN_PATH;delete env.LEAN_SRC_PATH
const hash=b=>createHash('sha256').update(b).digest('hex')
function invoke(exe,args){const start=performance.now();const p=spawnSync(exe,args,{env,cwd:process.cwd(),encoding:'utf8',windowsHide:true,timeout:600000,maxBuffer:64<<20});return {seconds:(performance.now()-start)/1000,exit:p.status,stdout:p.stdout??'',stderr:p.stderr??'',error:p.error?.message??null}}
const sv=invoke(stock,['--version']),av=invoke(slean,['--version']),marker=invoke(slean,['--slean-version']),notMarker=invoke(stock,['--slean-version'])
assert.ok(sv.exit===0&&av.exit===0&&sv.stdout.includes('version '+pinned+',')&&av.stdout.includes('version '+pinned+','),'Use the pinned Lean '+pinned+' release for both')
assert.ok(marker.exit===0&&/slean\s+\S+/.test(marker.stdout)&&notMarker.exit!==0,'The two executables must be slean and stock Lean, not two copies of slean')
const median=xs=>{const ys=[...xs].sort((a,b)=>a-b),i=Math.floor(ys.length/2);return ys.length%2?ys[i]:(ys[i-1]+ys[i])/2}
const data={schemaVersion:1,lean:pinned,slean:marker.stdout.trim(),stockVersion:sv.stdout.trim(),samples:[],note:'Differential replay is a test, not a formal proof of the alternative implementation. Stock release gates are unchanged.'}
for(const file of files.length?files:defaultFiles){
  const path=resolve(file), bytes=readFileSync(path),runs=[]
  for(let i=0;i<rounds;i++)for(const [label,exe] of i%2?[['slean',slean],['stock',stock]]:[['stock',stock],['slean',slean]]){
    const r=invoke(exe,[path]);runs.push({toolchain:label,seconds:r.seconds,exit:r.exit,stdoutSHA256:hash(r.stdout),stderr:r.stderr,error:r.error});assert.equal(r.exit,0,label+' replay failed: '+r.stdout.slice(-2000)+' '+r.stderr.slice(-1000));assert.match(r.stdout,/does not depend on any axioms/,'Missing standalone audit output');assert.equal(r.stderr,'',label+' emitted warnings/errors')
  }
  assert.equal(new Set(runs.map(r=>r.stdoutSHA256)).size,1,'Different replay output: '+file)
  const a=median(runs.filter(r=>r.toolchain==='stock').map(r=>r.seconds)),b=median(runs.filter(r=>r.toolchain==='slean').map(r=>r.seconds))
  data.samples.push({file,bytes:bytes.length,sourceSHA256:hash(bytes),runs,stockMedianSeconds:a,sleanMedianSeconds:b,speedup:a/b})
}
console.log(JSON.stringify(data,null,2))
